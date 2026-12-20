# FE-073 · Behavioral axioms in restricted games

*Human review pending*

# Part I. The principal result

## 1. The question and the answer

Sandomirskiy, Sung, Tamuz and Wincelberg, in [*Monotonicity and Bracketing in Games*, p. 25](https://tamuz.caltech.edu/papers/risky_games.pdf#page=25), motivate the question of whether behavioral restrictions derived on general games survive when the admissible games are restricted to symmetric games or to zero-sum games.

The question matters because a behavioral characterization can depend heavily on the richness of its domain. An argument that combines arbitrary decision problems, for example, might implicitly require asymmetric incentives or the ability to create aggregate surplus. Neither operation is obviously available on the domains considered here.

For finite normal-form games, the answer depends on two conventions concerning the solution concept and the meaning of payoff monotonicity.

**Under the convention that a solution correspondence is anonymous across players, expected-payoff monotonicity and bracketing imply the same Nash-or-logit restriction on each restricted domain.** The conclusion also holds on their intersection.

If the two named axioms are literally the only behavioral assumptions, the common-parameter conclusion is false. Different players can exhibit different logit precisions while satisfying both axioms.

A further ambiguity concerns the meaning of payoff monotonicity. Replacing comparisons of expected payoffs with comparisons by first-order stochastic dominance produces a broader characterization involving a common evaluation of payoff risk.

The central insight is that independent composition of games imposes an algebraic structure on observed choices. Expected-payoff differences add under composition, while choice probabilities multiply. Consequently, log probability ratios and payoff differences obey the same addition rule. Monotonicity then imposes a common proportionality factor whenever inferior actions receive positive probability.

The restricted domains retain the operations needed for this argument.

Part I establishes the expected-payoff characterization. Part II explains the role of anonymity. Part III considers alternative interpretations and qualifications. Part IV supplies the technical arguments concerning equilibrium existence, stochastic dominance and measure representation, together with a guide to the corresponding Lean declarations.

## 2. Economic environment and behavioral axioms

### 2.1. Games and mixed strategies

Fix a finite player set $I$, with $n=|I|\geq2$. A game $G$ specifies finite, nonempty action sets $A_i^G$ and payoffs

$$
u_i^G:\prod_{j\in I}A_j^G\longrightarrow\mathbb R.
$$

A mixed-strategy profile is a collection

$$
p=(p_i)_{i\in I},
\qquad p_i\in\Delta(A_i^G).
$$

Players randomize independently. The probability of a pure profile $x$ is therefore

$$
P_p(x)=\prod_{j\in I}p_j(x_j).
$$

Write

$$
U_i^G(a;p)
=
\sum_x P_p(x)\,u_i^G(a,x_{-i})
$$

for player $i$'s expected payoff from choosing $a$ against the other players' strategies.

The expression sums over complete profiles but replaces player $i$'s realized action with $a$. Consequently, it is independent of $p_i$. In particular, it defines the payoff of an action receiving zero probability.

The same construction defines the entire payoff lottery associated with a pure deviation. For every function $f:\mathbb R\to\mathbb R$, its expectation under that lottery is

$$
\mathbb E[f(X_{i,a}^G(p))]
=
\sum_x P_p(x)f\bigl(u_i^G(a,x_{-i})\bigr).
$$

This lottery also depends only on the opponents' strategies.

These observations matter throughout the proof. A best-response condition must compare supported actions with every available deviation, including actions that the player never chooses.

### 2.2. Restricted domains

A game is **symmetric** if players share a common action set $A$ and, for every permutation $\sigma$ of the players,

$$
u_i^G(x\circ\sigma)=u_{\sigma(i)}^G(x).
$$

A game is **zero-sum** if

$$
\sum_{i\in I}u_i^G(x)=0
$$

at every pure profile $x$.

The zero-sum definition permits more than two players. It imposes no symmetry requirement.

Let $\mathcal D_S$ and $\mathcal D_Z$ denote the respective domains. Both contain games with arbitrarily large finite action sets and arbitrary real payoff magnitudes, subject to their defining restrictions.

Their intersection, denoted by

$$
\mathcal D_{SZ}=\mathcal D_S\cap\mathcal D_Z,
$$

consists of games satisfying both conditions simultaneously.

All three domains are considered separately, with the player set held fixed.

### 2.3. Solution correspondences

A solution correspondence $S$ assigns every admissible game a nonempty collection of mixed-strategy profiles,

$$
\varnothing\neq S(G)\subseteq\prod_i\Delta(A_i^G).
$$

No uniqueness assumption is imposed. The behavioral axioms apply to every selected profile.

A correspondence is **anonymous** if renaming players commutes with selection. Formally, writing $G^\sigma$ and $p^\sigma$ for the renamed game and profile,

$$
p\in S(G)
\quad\Longleftrightarrow\quad
p^\sigma\in S(G^\sigma).
\tag{A}
$$

Here the permutation takes each new player name to its old name, so the renamed player $i$ has the original menu and strategy of player $\sigma(i)$.

An anonymous correspondence can select asymmetric profiles in a symmetric game. It must also select their player permutations.

Game symmetry is a property of the economic environment. Anonymity is a property of the solution correspondence. Their distinction is essential.

### 2.4. Expected-payoff monotonicity

For every admissible game, selected profile, player and pair of actions, require

$$
U_i^G(a;p)>U_i^G(b;p)
\quad\Longrightarrow\quad
p_i(a)\geq p_i(b).
\tag{M}
$$

A strictly better action must receive at least as much probability as a strictly worse action.

The conclusion is weak. Uniform randomization satisfies this axiom. Equal expected payoffs impose no direct restriction.

### 2.5. Bracketing

Given games $G,H$ on the same player set, construct their additive product $G\oplus H$. Player $i$ chooses an action pair

$$
(a_i,b_i)\in A_i^G\times A_i^H,
$$

and receives the sum of the component payoffs,

$$
u_i^{G\oplus H}(x,y)=u_i^G(x)+u_i^H(y).
$$

For mixed profiles $p,q$, define their independent product by

$$
(p\otimes q)_i(a,b)=p_i(a)q_i(b).
$$

Bracketing requires

$$
p\in S(G),\quad q\in S(H)
\quad\Longrightarrow\quad
p\otimes q\in S(G\oplus H).
\tag{B}
$$

This is a forward inclusion applying to every pair of selections. The product game may possess additional selected profiles.

The requirement also applies when $G=H$, including when the two selected profiles of that game differ.

Economically, behavior prescribed for two separate decisions remains admissible when the decisions are undertaken together, with additive payoffs and independent randomization across decisions.

## 3. The principal characterization

Let $\operatorname{NE}(G)$ denote the set of mixed Nash equilibria of $G$. Equivalently, $p\in\operatorname{NE}(G)$ if, for every player $i$,

$$
\operatorname{supp}(p_i)
\subseteq
\arg\max_{a\in A_i^G}U_i^G(a;p).
$$

For a finite precision $\beta\geq0$, let $\operatorname{LQRE}_\beta(G)$ denote the profiles satisfying

$$
p_i(a)=
\frac{\exp\!\left(\beta U_i^G(a;p)\right)}
{\displaystyle\sum_{c\in A_i^G}
\exp\!\left(\beta U_i^G(c;p)\right)}
\tag{1}
$$

for every player and action.

These are logit quantal response equilibria. Expected payoffs are evaluated against the strategies appearing in the same profile, making (1) an equilibrium fixed-point condition.

**Theorem 1 (Expected-payoff characterization).** Let $\mathcal D$ be the entire symmetric domain, the entire zero-sum domain, or their intersection. Suppose $S$ is an anonymous, nonempty solution correspondence satisfying bracketing on $\mathcal D$. Then expected-payoff monotonicity is equivalent to

$$
\boxed{
\begin{aligned}
&\big[\forall G\in\mathcal D,\;
S(G)\subseteq\operatorname{NE}(G)\big]\\
&\quad\lor\\
&\big[\exists\beta\in[0,\infty),\;
\forall G\in\mathcal D,\;
S(G)\subseteq\operatorname{LQRE}_\beta(G)\big].
\end{aligned}}
\tag{2}
$$

The quantifier order is substantive. A single branch applies throughout the domain. In the logit branch, one precision works across all games, selections and players.

Precision zero gives uniform randomization. Nash equilibrium permits arbitrary mixing among actions maximizing expected payoff over the entire menu.

The theorem establishes inclusion in an equilibrium family. It does not require the correspondence to select every member of that family.

The equivalence is conditional on anonymity and bracketing. An arbitrary subcorrespondence of an equilibrium family need not preserve either property.

### 3.1. A binary calibration game

Consider the binary-action game

$$
u_i(x)=x_i-\frac{1}{n-1}\sum_{j\neq i}x_j,
\qquad x_i\in\{0,1\}.
\tag{3}
$$

The game is symmetric. It is also zero-sum, because each player's bit appears once positively and with total weight one negatively in the other players' payoffs.

Moreover,

$$
u_i(1,x_{-i})-u_i(0,x_{-i})=1
$$

for every opposing profile. Thus

$$
U_i(1;p)-U_i(0;p)=1
$$

for every mixed profile, and the corresponding deviation lotteries satisfy

$$
X_{i,1}\overset{d}{=}X_{i,0}+1.
\tag{4}
$$

This game identifies the parameter in the logit branch of Theorem 1. The logit odds formula gives

$$
\frac{p_i(1)}{p_i(0)}=e^\beta,
$$

and hence

$$
\boxed{\beta=\log\frac{p_i(1)}{p_i(0)}.}
\tag{5}
$$

Every finite-precision logit equilibrium assigns positive probability to zero. Every Nash equilibrium of the calibration game assigns probability one to one.

Since the calibration game belongs to all three domains and the correspondence is nonempty there, the two branches of Theorem 1 are mutually exclusive on those domains. Within the logit branch, the common precision is unique.

The same calibration game will identify precisions under the alternative evaluation of payoff risk considered in Part III.

## 4. Proof of Theorem 1

### 4.1. Why the restricted domains suffice

The proof uses two operations on games.

First, renaming players preserves admissibility. A symmetric game is invariant under renaming. For a zero-sum game, renaming merely permutes the summands in the aggregate payoff.

Second, additive products preserve admissibility. Two symmetric games with common menus $A$ and $B$ produce a symmetric game with common menu $A\times B$. For zero-sum games,

$$
\sum_i u_i^{G\oplus H}(x,y)
=
\sum_i u_i^G(x)+\sum_i u_i^H(y)=0.
$$

These arguments also establish closure of the intersection.

The decisive payoff identity is

$$
U_i^{G\oplus H}((a,b);p\otimes q)
=
U_i^G(a;p)+U_i^H(b;q).
\tag{6}
$$

Indeed, identifying a pure profile of the product game with a pair $(x,y)$ of component profiles gives

$$
P_{p\otimes q}(x,y)=P_p(x)P_q(y).
$$

Consequently,

$$
\begin{aligned}
&U_i^{G\oplus H}((a,b);p\otimes q)\\
&=\sum_{x,y}P_p(x)P_q(y)
  \bigl[u_i^G(a,x_{-i})+u_i^H(b,y_{-i})\bigr]\\
&=U_i^G(a;p)+U_i^H(b;q),
\end{aligned}
$$

using total probability one in each component.

This calculation includes unsupported deviations.

The analogous distributional statement is that the payoff lottery of an action pair is the convolution of the two component payoff lotteries. In other words, it has the law of the sum of independent draws from those lotteries.

Thus every game constructed in the expected-payoff proof remains within the relevant restricted domain.

In fact, the expected-payoff argument applies to any domain closed under player renaming and additive products. The symmetric and zero-sum domains are economically important instances of this more general observation.

### 4.2. From equilibrium selections to scalar comparisons

Define a relation $R(x,r,s)$ by requiring the existence of an admissible game, selected profile, player and two actions $a,b$ with

$$
x=U_i^G(a;p)-U_i^G(b;p),
\qquad r=p_i(a),\qquad s=p_i(b).
$$

Each observation records an actual payoff comparison and the associated choice probabilities.

The relation satisfies three rules.

**Reversal.** Interchanging the actions gives

$$
R(x,r,s)\Longrightarrow R(-x,s,r).
\tag{7}
$$

**Composition.** Two observations generate

$$
R(x,r,s),\ R(y,v,w)
\Longrightarrow R(x+y,rv,sw).
\tag{8}
$$

**Order.** Monotonicity gives

$$
R(x,r,s),\ x>0\Longrightarrow r\geq s.
\tag{9}
$$

Composition requires care. For observations belonging to the same player, bracket their selected profiles and compare the corresponding action pairs. Equation (6) gives the new payoff difference, and independence gives the new probabilities.

If the observations belong to different players, anonymity permits relabeling the second game so that its observed comparison belongs to the first player. Renaming preserves both the payoff difference and the probabilities. Composition can then proceed.

This is the step that turns player-specific behavior into a common behavioral restriction.

Without anonymity, all three rules remain available separately for each player's observations.

### 4.3. The scalar dichotomy

The classification follows from the three comparison rules and the elementary properties of choice probabilities.

#### Step 1. Either every supported action maximizes or an inferior action is supported

Suppose there is no observation

$$
R(d,r_0,s_0),\qquad d>0,\qquad s_0>0.
\tag{10}
$$

Then whenever an action receives positive probability, no available alternative has a strictly higher expected payoff.

Hence, for every selected profile and player,

$$
\operatorname{supp}(p_i)
\subseteq
\arg\max_{c\in A_i^G}U_i^G(c;p).
$$

Each player's mixed strategy is a best response, so every selected profile is Nash.

To verify the mixed-deviation implication explicitly, let

$$
M_i=\max_{a\in A_i^G}U_i^G(a;p).
$$

The support condition gives

$$
\sum_b p_i(b)U_i^G(b;p)=M_i.
$$

For every alternative mixed strategy $q_i$,

$$
\sum_a q_i(a)U_i^G(a;p)\leq M_i.
$$

This proves the first branch of (2).

Otherwise, fix a witness satisfying (10). Monotonicity implies

$$
r_0\geq s_0>0.
$$

#### Step 2. One supported inferior action forces full support everywhere

Consider any observation $R(x,r,s)$ with $s>0$. Repeated composition with the witness yields, for each natural number $m$,

$$
R(x+md,\;rr_0^m,\;ss_0^m).
\tag{11}
$$

Choose $m$ sufficiently large that $x+md>0$. Monotonicity applied to (11) gives

$$
rr_0^m\geq ss_0^m>0.
$$

Therefore $r>0$.

Every probability distribution on a finite, nonempty action set has a supported action. Comparing any other action with that supported action establishes full support throughout the correspondence.

The economic force of the argument is that repeated, independently chosen payoff advantages can compensate for any fixed disadvantage. A zero probability would survive every such composition and eventually contradict monotonicity.

#### Step 3. Pass to log odds

All choice probabilities are now positive. Associate with each observation the pair

$$
(x,y)=\left(x,\log r-\log s\right).
$$

Let $L$ be the resulting set of pairs.

Reversal and composition imply

$$
(x,y)\in L\Longrightarrow(-x,-y)\in L
$$

and

$$
(x,y),(u,v)\in L
\Longrightarrow(x+u,y+v)\in L.
$$

In particular, every integer multiple of an observed pair is available. Zero is obtained by combining a comparison with its reverse.

Monotonicity becomes

$$
(x,y)\in L,\quad x>0
\quad\Longrightarrow\quad y\geq0.
\tag{12}
$$

For the reference witness, write

$$
\ell_0=\log r_0-\log s_0\geq0.
$$

Then $(d,\ell_0)\in L$, with $d>0$.

#### Step 4. Integer repetition identifies a common slope

Take an arbitrary $(x,y)\in L$. We claim

$$
\ell_0x\leq dy.
\tag{13}
$$

Suppose instead that

$$
\delta=\ell_0x-dy>0.
$$

Choose a positive integer $m$ satisfying

$$
m\delta>\ell_0d.
\tag{14}
$$

Define

$$
k=\left\lceil\frac{mx}{d}\right\rceil-1.
$$

The ceiling convention ensures

$$
kd<mx\leq(k+1)d.
\tag{15}
$$

The first inequality remains strict even when $mx/d$ is an integer. The integer $k$ may be negative, which is permissible because reversal supplies negative multiples.

Composition produces the log comparison

$$
(mx-kd,\;my-k\ell_0)\in L.
$$

By (15), its first coordinate is strictly positive. Equation (12) therefore requires

$$
my-k\ell_0\geq0.
$$

Since $d>0$ and $\ell_0\geq0$, we obtain

$$
\begin{aligned}
m\delta
&=m\ell_0x-mdy\\
&\leq(k+1)d\ell_0-kd\ell_0\\
&=d\ell_0,
\end{aligned}
$$

contradicting (14).

This proves (13). Applying the same argument to $(-x,-y)$ gives the reverse inequality. Consequently,

$$
dy=\ell_0x.
$$

Setting

$$
\beta=\frac{\ell_0}{d}\geq0
$$

yields the common relationship

$$
\boxed{\log\frac{r}{s}=\beta x}
\tag{16}
$$

for every observation.

The argument requires neither continuity of behavior in payoffs nor access to arbitrary real multiples of a game. Integer repetition and the Archimedean property of the real numbers suffice.

It also covers $\ell_0=0$, which forces every observed log-odds difference to vanish.

#### Step 5. Normalize the probabilities

For an arbitrary player and menu, (16) gives

$$
p_i(a)=
e^{\beta(U_i^G(a;p)-U_i^G(b;p))}p_i(b).
$$

Fix a supported reference action $b$. Defining

$$
C_i=p_i(b)e^{-\beta U_i^G(b;p)}
$$

gives

$$
p_i(a)=C_i e^{\beta U_i^G(a;p)}
$$

for every action. Summing over the menu identifies $C_i$ and establishes (1).

The reference witness was chosen once from the pooled relation. Hence the same $\beta$ applies to every observation in the entire domain.

This proves necessity.

### 4.4. Sufficiency and feasibility

Every Nash profile satisfies (M). An action with a strictly superior alternative must receive zero probability.

Every logit profile with nonnegative precision also satisfies (M), by monotonicity of the exponential function.

Consequently, either inclusion in (2) implies (M). This completes the proof of Theorem 1. $\square$

The full Nash and fixed-precision logit families also possess the required closure properties.

For Nash, a supported action pair consists of two supported component actions. Their maximizing inequalities add by (6).

For logit, exponentiating the additive payoff identity gives

$$
e^{\beta(U_i^G(a;p)+U_i^H(b;q))}
=
e^{\beta U_i^G(a;p)}e^{\beta U_i^H(b;q)}.
$$

The normalizing denominator factors in exactly the same way. Thus the independent product of two logit equilibria at the same precision is a logit equilibrium at that precision.

Both full families are anonymous because renaming players preserves deviation payoffs and the corresponding response conditions.

Finally, the finite-simplex fixed-point theorem gives existence of logit equilibria in every finite game. A compactness argument as precision tends to infinity gives existence of Nash equilibria. Appendix A supplies these arguments, including the combinatorial derivation of the fixed-point theorem used in the supplied Lean development.

The two branches therefore describe genuine, nonempty solution correspondences.

# Part II. The role of anonymity

## 5. Why anonymity cannot be omitted

### 5.1. The player-specific conclusion

Without anonymity, the scalar comparison argument remains available separately for each player.

**Proposition 1 (Player-specific characterization).** Suppose $S$ is a nonempty solution correspondence satisfying bracketing and expected-payoff monotonicity on a domain closed under player renaming and additive products. Then, for every player $i$, at least one of the following alternatives holds. For example, uniform play in games with identically zero payoffs can satisfy both alternatives.

**Best-response branch.** For every admissible game $G$ and every $p\in S(G)$,

$$
\boxed{
\operatorname{supp}(p_i)
\subseteq
\arg\max_{a\in A_i^G}U_i^G(a;p).
}
\tag{17}
$$

**Personal logit branch.** There exists a finite $\beta_i\geq0$ such that, for every admissible game $G$, every $p\in S(G)$ and every $a\in A_i^G$,

$$
p_i(a)=
\frac{\exp(\beta_i U_i^G(a;p))}
{\displaystyle\sum_{c\in A_i^G}
\exp(\beta_i U_i^G(c;p))}.
\tag{18}
$$

The disjunction lies inside the player quantifier. Both the branch and the precision may depend on the player.

In (17), the maximization ranges over the entire action set. Every supported action must weakly outperform every pure deviation.

**Proof.** Fix $i$ and construct the relation in §4.2 using only observations belonging to that player. Bracketing supplies composition directly, and the remaining arguments in §4.3 apply unchanged. $\square$

**Domain qualification.** The statement above uses the domain structure of the supplied Lean declaration `Correspondence.playerRestriction`. In that formalization, a `Domain` carries both product closure and renaming closure.

The mathematical proof of Proposition 1 uses only product closure. Indeed, the player-specific comparison rules require no movement of observations between players. Consequently, the proposition extends to domains closed under additive products alone, provided the correspondence and bracketing condition are defined on such domains. This relaxation is a supplementary mathematical observation.

### 5.2. Heterogeneous positive precisions

Assign each player a fixed positive precision $\beta_i$, with at least two distinct values. Across every admissible game, select all profiles satisfying (18) simultaneously for all players.

Such equilibria exist by the continuous fixed-point argument in Appendix A. They satisfy bracketing because each player's precision remains the same across component games.

They even satisfy strict expected-payoff monotonicity, strict lottery monotonicity as defined in §9, and equal treatment of actions with identical payoff laws.

In the binary calibration game (3), every selected profile satisfies

$$
p_i(1)=\frac{e^{\beta_i}}{1+e^{\beta_i}},
\qquad
p_i(0)=\frac{1}{1+e^{\beta_i}}.
$$

For example, precisions one and two produce probabilities of choosing one of approximately $0.731$ and $0.881$, respectively.

Every player assigns positive probability to a strictly inferior action, excluding Nash equilibrium. The log odds identify the personal precisions,

$$
\log\frac{p_i(1)}{p_i(0)}=\beta_i.
$$

Two different precisions exclude every common-precision logit representation.

The correspondence fails anonymity because its behavioral parameters attach to player identities. In the symmetric calibration game, exchanging two players with different precisions produces a profile that violates their assigned response equations.

The same example excludes the common risk-evaluation characterization developed in §6. Every evaluation permitted there assigns a difference of exactly one to a unit translation of a payoff lottery. Changing the common evaluation therefore cannot reconcile the conflicting precisions.

This counterexample applies to the symmetric domain, the zero-sum domain and their intersection.

### 5.3. Different players can occupy different branches

A further elementary construction shows that the player-specific disjunction genuinely permits different branches. This construction supplements the cited Lean declarations.

Fix a designated player $k$. In every game require all other players to randomize uniformly, and allow player $k$ to use any mixed best response to those uniform opponents.

The correspondence is nonempty because a finite menu has a maximizing action. It satisfies (M) because player $k$ assigns probability only to actions maximizing expected payoff over the entire menu, while every other player assigns equal probability to all actions.

It also brackets. Uniform strategies multiply to uniform strategies on product menus, and the designated player's component maximizing inequalities add.

In game (3), player $k$ chooses one with probability one, while every other player chooses each bit with probability $1/2$.

The designated player's behavior cannot satisfy any finite-precision logit rule. The other players' behavior cannot satisfy (17).

Thus dropping anonymity allows both heterogeneous precisions and heterogeneous branches.

# Part III. Alternative interpretations and qualifications

## 6. Payoff monotonicity through lotteries

### 6.1. Lottery monotonicity

Expected-payoff monotonicity compares actions through their means. A weaker behavioral premise compares their entire payoff distributions by first-order stochastic dominance.

Let $X_{i,a}$ denote the payoff lottery generated by choosing $a$ against $p_{-i}$. Say $X$ strictly first-order stochastically dominates $Y$, written $X\succ_{\mathrm{FOSD}}Y$, if

$$
\Pr(X\geq z)\geq\Pr(Y\geq z)
$$

for every threshold $z$, with strict inequality somewhere.

Lottery monotonicity requires

$$
X_{i,a}\succ_{\mathrm{FOSD}}X_{i,b}
\quad\Longrightarrow\quad
p_i(a)\geq p_i(b).
\tag{LM}
$$

For finite lotteries, strict first-order stochastic dominance implies a strictly greater mean. Consequently, (M) implies (LM).

The converse fails, as the separation example in §8 demonstrates.

### 6.2. Entropic evaluations

Write $\overline{\mathbb R}=[-\infty,+\infty]$ for the extended real line, equipped with its order topology. For a finite payoff lottery $X$, define

$$
K_t(X)=
\begin{cases}
\displaystyle\frac{\log\mathbb E[e^{tX}]}{t},
& t\in\mathbb R\setminus\{0\},\\[6pt]
\mathbb E[X],&t=0,\\
\min\operatorname{supp}X,&t=-\infty,\\
\max\operatorname{supp}X,&t=+\infty.
\end{cases}
\tag{19}
$$

The support consists of payoff values occurring with positive probability.

The parameter $t$ determines how the evaluation responds to payoff risk.

- Negative $t$ emphasizes unfavorable outcomes.
- At $t=0$, the evaluation is the ordinary mean.
- Positive $t$ emphasizes favorable outcomes.
- The two infinite parameters recover the worst and best possible outcomes in the lottery's support.

For finite $t$, the evaluation has a familiar certainty-equivalent interpretation. Define the increasing utility function

$$
v_t(x)=
\begin{cases}
-e^{tx},&t<0,\\
x,&t=0,\\
e^{tx},&t>0.
\end{cases}
$$

Then

$$
v_t(K_t(X))=\mathbb E[v_t(X)].
$$

For $t<0$, the utility is strictly concave and represents risk aversion. For $t>0$, it is strictly convex and represents risk seeking. The case $t=0$ represents risk neutrality.

For a Borel probability measure $\mu$ on $\overline{\mathbb R}$, define

$$
V_\mu(X)=\int_{\overline{\mathbb R}} K_t(X)\,d\mu(t).
\tag{20}
$$

The measure $\mu$ determines how payoff risk is evaluated. Expected payoff corresponds to $\mu=\delta_0$.

The logit precision $\beta$, when present, has a separate role. It controls how strongly choice probabilities respond to differences in the resulting evaluations.

For independent lotteries $X,Y$,

$$
K_t(X+Y)=K_t(X)+K_t(Y)
$$

at every extended parameter. For finite nonzero $t$, this follows from factorization of exponential moments. At zero it follows from linearity of expectation. At the endpoints it follows because independent draws can attain their respective support extrema simultaneously.

Translation by a constant also gives

$$
K_t(X+c)=K_t(X)+c.
$$

Integrating preserves both identities,

$$
\begin{aligned}
V_\mu(X+Y)&=V_\mu(X)+V_\mu(Y),\\
V_\mu(X+c)&=V_\mu(X)+c.
\end{aligned}
\tag{21}
$$

The first identity assumes independence.

For every $t$,

$$
\min\operatorname{supp}X
\leq K_t(X)\leq
\max\operatorname{supp}X.
\tag{22}
$$

For finite parameters, these bounds follow from the certainty-equivalent interpretation and the monotonicity of $v_t$. At the endpoints they follow directly from the definition.

Thus each score function is bounded. Appendix C establishes its continuity on the entire extended real interval, ensuring that (20) is well defined.

### 6.3. The lottery characterization

**Theorem 2 (Lottery characterization).** Let $\mathcal D$ be the entire symmetric domain, the entire zero-sum domain, or their intersection. Suppose $S$ is an anonymous, nonempty solution correspondence satisfying bracketing on $\mathcal D$.

Then lottery monotonicity is equivalent to the following disjunction.

**Support branch.** There exists a common Borel probability measure $\mu$ on $\overline{\mathbb R}$, satisfying

$$
\mu(\{-\infty\})=\mu(\{+\infty\})=0,
\tag{23}
$$

such that every admissible game, selected profile, player and pair of actions satisfy

$$
p_i(b)>0
\quad\Longrightarrow\quad
V_\mu(X_{i,a})\leq V_\mu(X_{i,b}).
\tag{24}
$$

Equivalently,

$$
\operatorname{supp}(p_i)
\subseteq
\arg\max_{a\in A_i^G}V_\mu(X_{i,a}).
$$

**Logit branch.** There exist a common Borel probability measure $\mu$ on $\overline{\mathbb R}$ and a common finite precision $\beta\geq0$ such that every admissible game, selected profile, player and action satisfy

$$
p_i(a)=
\frac{\exp\!\left(\beta V_\mu(X_{i,a})\right)}
{\displaystyle\sum_{c\in A_i^G}
\exp\!\left(\beta V_\mu(X_{i,c})\right)}.
\tag{25}
$$

Endpoint masses are permitted in the logit branch.

The measure and, where applicable, the precision are fixed throughout the domain. The support condition compares every supported action with all pure deviations.

With a nonlinear evaluation of risk, this condition does not itself assert optimality against arbitrary mixed deviations evaluated as compound payoff lotteries.

As in Theorem 1, the calibration game distinguishes the two branches and identifies the finite precision in the logit branch. The theorem makes no uniqueness claim about the representing measure $\mu$.

## 7. Proof of the lottery characterization

The proof requires additional arguments because a payoff lottery generally cannot be summarized by its mean under (LM).

The idea is to associate each comparison with a function of the entropic parameter, use repeated independent composition to obtain an ordering of those functions, and then construct a common additive evaluation consistent with all observed comparisons.

The following roadmap separates the main steps.

| Step | Mathematical purpose |
|---|---|
| Eventual dominance | Convert uniform entropic advantages into probability inequalities. |
| Binary calibration | Determine whether the correspondence belongs to the support or logit branch. |
| Additive separation | Construct one evaluation consistent with every observed comparison. |
| Measure representation | Express that evaluation as a mixture of entropic scores. |
| Endpoint obstruction | Establish the additional restriction required for support maximization. |
| Sufficiency | Recover lottery monotonicity from each equilibrium restriction. |

### 7.1. A uniform entropic advantage implies eventual stochastic dominance

For two finite lotteries $X,Y$, suppose that there exists $g>0$ such that

$$
K_t(X)-K_t(Y)\geq g
\qquad
\text{for every }t\in\overline{\mathbb R}.
\tag{26}
$$

Let $X^{(m)}$ and $Y^{(m)}$ denote sums of $m$ independent copies of the corresponding lotteries.

**Lemma 1 (Eventual dominance).** Under (26), for all sufficiently large positive integers $m$,

$$
X^{(m)}\succ_{\mathrm{FOSD}}Y^{(m)}.
\tag{27}
$$

The key difficulty is obtaining a single repetition count that works simultaneously for every threshold, including thresholds at which the distributions have atoms.

Appendix B proves the lemma using concentration inequalities and exponential tilting.

### 7.2. Transfer the probabilistic comparison to choice probabilities

An observed lottery comparison consists of payoff laws $X,Y$ and their choice probabilities $r,s$, drawn from an actual selected profile.

Anonymity allows observations from different players to be realized at a common player. Bracketing allows their independent composition.

In particular, repeating an observed comparison $m$ times produces the payoff laws $X^{(m)},Y^{(m)}$ and the choice probabilities $r^m,s^m$.

If (26) holds, Lemma 1 and lottery monotonicity give

$$
r^m\geq s^m
$$

for sufficiently large positive $m$. Hence

$$
\boxed{r\geq s.}
\tag{28}
$$

Thus the original behavioral axioms imply probability ordering whenever the entropic advantage is uniformly positive.

This implication is derived from stochastic dominance and observed product behavior. No monotonicity in an entropic evaluation is assumed as an economic primitive.

### 7.3. Calibrate with the binary game

Choose a selected profile of game (3) and fix a player. Write $a$ and $b$ for that player's probabilities of choosing one and zero, respectively.

The corresponding payoff lotteries have the form $Z+1$ and $Z$, where $Z$ retains the actual opposing randomizations in the selected profile. Therefore their score difference is identically one,

$$
K_t(Z+1)-K_t(Z)=1
$$

for every extended parameter $t$.

Lottery monotonicity gives $a\geq b$, and $a+b=1$.

There are two cases.

#### Case A. The low bit is unused

Suppose $b=0$, so $a=1$. Consider any observed comparison $X,Y,r,s$ with $s>0$.

Its score difference

$$
D(t)=K_t(X)-K_t(Y)
$$

cannot be uniformly positive.

Indeed, if $D(t)\geq e>0$ everywhere, choose a positive integer $m$ with $me>1$. Combine $m$ copies of the observation with the reversed binary comparison.

The resulting score difference is

$$
mD(t)-1\geq me-1>0
$$

uniformly. Its two probabilities are

$$
r^m b=0,
\qquad
s^m a>0.
$$

This contradicts (28).

Collect all score differences against supported actions in a set $C$. The preceding argument shows that $C$ contains no uniformly positive function.

It contains the zero function, obtained by comparing a supported action with itself, and is closed under addition by bracketing. In particular, the product of two supported reference actions remains supported.

#### Case B. The low bit is supported

Suppose $b>0$. Then $a\geq b>0$.

Every score difference $D$ is bounded by (22). Given an observation with $s>0$, append sufficiently many copies of the binary comparison to make the combined score difference uniformly positive.

Equation (28) then yields

$$
ra^m\geq sb^m>0,
$$

so $r>0$.

This establishes full support throughout the correspondence.

Define the calibration precision

$$
\beta=\log a-\log b\geq0.
$$

For an arbitrary observation, write

$$
D(t)=K_t(X)-K_t(Y),
\qquad
\ell=\log r-\log s.
$$

The observed pairs $(D,\ell)$ are closed under addition and reversal. The binary comparison supplies the pair $(1,\beta)$, where the first coordinate is the constant function one.

For any constant lower bound $c$ on $D$, the integer comparison argument gives

$$
D(t)\geq c\ \text{for all }t
\quad\Longrightarrow\quad
\beta c\leq\ell.
\tag{29}
$$

To see this, suppose $\beta c-\ell>0$. Choose a positive integer $m$ with

$$
m(\beta c-\ell)>\beta
$$

and put $k=\lceil mc\rceil-1$. Then

$$
k<mc\leq k+1.
$$

The composed score difference $mD-k$ is uniformly positive, since it is bounded below by $mc-k>0$. Its log odds must therefore satisfy

$$
m\ell-k\beta\geq0.
$$

Combining the two inequalities gives

$$
m(\beta c-\ell)\leq\beta,
$$

a contradiction.

**Zero precision.** If $\beta=0$, boundedness supplies a lower bound for every observed score difference. Equation (29) gives $\ell\geq0$. Applying it to the reversed comparison gives $-\ell\geq0$.

Thus $\ell=0$ for every observation. Every menu is uniform, and the choice of evaluation measure is immaterial. Equation (25) holds with $\beta=0$, for example with $\mu=\delta_0$.

**Positive precision.** Suppose $\beta>0$. Form the set $C$ of adjusted score differences

$$
F(t)=D(t)-\frac{\ell}{\beta}.
\tag{30}
$$

This collection contains zero and is closed under addition. Reversing an observation also replaces $F$ by $-F$.

Crucially, no member of $C$ is uniformly positive. If $F(t)\geq e>0$ everywhere, then

$$
D(t)\geq e+\frac{\ell}{\beta}.
$$

Equation (29) implies

$$
\beta e+\ell\leq\ell,
$$

which contradicts $\beta e>0$.

Both the support case and the positive-precision case have therefore produced additive collections of functions containing no uniformly positive member.

### 7.4. Construct a common additive evaluation

The following separation result applies to either collection.

**Lemma 2 (Additive evaluation).** Let $C$ be a collection of real functions on $\overline{\mathbb R}$ containing zero, closed under addition and containing no uniformly positive function. Then there exists a functional $P$ on bounded real functions such that

$$
P(c)=c
$$

for constant functions,

$$
P(f+h)=P(f)+P(h),
$$

$$
f\leq h\quad\Longrightarrow\quad P(f)\leq P(h),
$$

and

$$
P(f)\leq0
\qquad\text{for every bounded }f\in C.
\tag{31}
$$

Appendix C proves the lemma through a maximal extension and a supremum construction. In particular, the proof obtains order preservation from additive closure without assuming closure under arbitrary real scaling.

In the support case, (31) gives

$$
P(K_\cdot(X))\leq P(K_\cdot(Y))
$$

whenever $Y$ is chosen with positive probability.

In the positive-precision case, each adjusted score difference and its negative belong to $C$. Consequently, both must receive evaluation zero. Using (30),

$$
\ell
=
\beta\left[
P(K_\cdot(X))-P(K_\cdot(Y))
\right].
\tag{32}
$$

Normalization, exactly as in §4.3, yields the logit formula for the common evaluation

$$
X\longmapsto P(K_\cdot(X)).
$$

The same functional works for all games, selections and players because $C$ was constructed from their pooled observations.

### 7.5. Represent the evaluation by a probability measure

The functional obtained in Lemma 2 is additive, normalized and order-preserving on bounded functions.

Appendix C shows that these properties imply real homogeneity. The restriction of $P$ to continuous functions on the compact extended real interval is therefore a positive linear functional.

The same appendix establishes continuity of every entropic score function

$$
t\longmapsto K_t(X)
$$

and constructs a Borel probability measure $\mu$ satisfying

$$
P(f)=\int_{\overline{\mathbb R}}f(t)\,d\mu(t)
$$

for every continuous $f$.

Applying this representation to the entropic score functions yields

$$
P(K_\cdot(X))=V_\mu(X).
$$

The support case therefore gives (24), while the positive-precision case gives (25).

At this stage, the representing measure may have endpoint atoms in either branch. Their exclusion in the support branch requires a further economic argument.

### 7.6. Exclude endpoint atoms in the support branch

Fix the representing measure first. We can then choose the payoff scale and invoke nonemptiness to obtain a selection. We first establish the order property of the evaluations needed in this argument.

**Lemma 3 (Weak stochastic order and translation).** Suppose finite lotteries $X,Y$ satisfy

$$
\Pr(X\geq z)\geq\Pr(Y\geq z)
\qquad\text{for every }z\in\mathbb R.
$$

Then

$$
K_t(X)\geq K_t(Y)
$$

for every $t\in\overline{\mathbb R}$. Consequently,

$$
V_\mu(X)\geq V_\mu(Y)
$$

for every Borel probability measure $\mu$.

In particular, if $X,Y$ are realized on a common probability space and

$$
X\geq Y+1\quad\text{almost surely},
$$

then

$$
K_t(X)\geq K_t(Y)+1
$$

for every extended parameter, and

$$
V_\mu(X)\geq V_\mu(Y)+1.
$$

**Proof.** Weak upper-tail ordering implies weak ordering of the expectations of every increasing utility function on the finite union of the two supports. This follows by expressing such a function as a constant plus a nonnegative linear combination of upper-tail indicators.

Apply this observation to the increasing utilities $v_t$ of §6.2. Their certainty equivalents inherit the same ordering for every finite $t$.

Weak upper-tail ordering also orders both support extrema. The larger lottery cannot have a lower support minimum, since that would violate the tail inequality at the smaller lottery's minimum. It cannot have a lower support maximum, since that would violate the tail inequality at the smaller lottery's maximum.

This proves the score ordering at every parameter. Integration gives the corresponding evaluation ordering.

Finally, $X\geq Y+1$ almost surely implies that $X$ weakly stochastically dominates $Y+1$. Applying the preceding result and translation invariance proves the last two inequalities. $\square$

Now consider the three-action bilateral payoff matrix

$$
\begin{array}{c|rrr}
 & X&Y&Z\\ \hline
X&0&m&-1\\
Y&-m&0&1\\
Z&1&-1&0
\end{array}
\tag{33}
$$

with $m\geq1$.

Each player's payoff is the sum of the corresponding bilateral payoffs against all opponents. The resulting game is symmetric and zero-sum because the matrix is skew-symmetric.

Suppose a profile satisfies the support condition (24). Say a player *uses* an action if it receives positive probability.

By Lemma 3, an action yielding at least one additional unit of payoff at every supported opposing profile receives a strictly higher evaluation. This remains true when the deviating action itself is unused.

First, both $X$ and $Y$ must occur somewhere.

If no player uses $X$, then $Y$ improves on $Z$ by at least one against every supported opposing action. Consequently, nobody can use $Z$. But against opponents playing only $Y$, action $X$ strictly improves on $Y$.

Similarly, if no player uses $Y$, then $Z$ improves on $X$ by at least one against every supported opposing action. Once $X$ is excluded, $Y$ strictly improves on $Z$.

These contradictions establish the required presence of both exceptional actions.

Now suppose an endpoint $u\in\{-\infty,+\infty\}$ has mass $\alpha>0$. The common measure $\mu$ has already been fixed for the entire domain. Choose $m\geq1$ sufficiently large that

$$
\alpha m>2n.
\tag{34}
$$

The following elementary bound explains the importance of this scale. Suppose a deviation's score exceeds a supported action's score by at least $-2n$ at every parameter and by at least $m-2n$ at the specified endpoint. Its integrated advantage is then at least

$$
\int_{\overline{\mathbb R}}
\bigl[-2n+m\mathbf1_{\{u\}}(t)\bigr]\,d\mu(t)
=
-2n+\alpha m>0.
\tag{35}
$$

This contradicts support maximization.

#### An atom at $+\infty$

Choose a player $j$ who uses $Y$.

For every opponent $i\neq j$, action $X$ has a possible payoff of at least $m-n$, since $j$ plays $Y$ with positive probability. Independence ensures that this event occurs in some positive-probability opposing profile.

Every realization of $X$'s payoff is at least $-n$. Each alternative $Y$ or $Z$ has payoff at most $n$ in every realization.

By (22), the comparison of $X$ with either alternative therefore satisfies the bound in (35) at $u=+\infty$. Every opponent of $j$ must play $X$ exclusively.

Player $j$ now faces only $X$. Against these opponents, $Z$ strictly improves on $Y$, contradicting $j$'s use of $Y$.

#### An atom at $-\infty$

Suppose distinct players $i,j$ use $Y$ and $X$, respectively.

Player $i$'s action $Y$ has a possible payoff no greater than $n-m$. Its payoff is always at most $n$. Action $Z$ always yields at least $-n$.

Thus the comparison of $Z$ with $Y$ satisfies (35) at $u=-\infty$, contradicting player $i$'s use of $Y$.

It follows that no distinct players can use $X$ and $Y$, respectively. Since both actions must occur, they must be used by the same player, with every other player using only $Z$.

That common user strictly prefers $Y$ to $X$ against opponents playing only $Z$. This again contradicts support maximization.

Both endpoint atoms are therefore impossible.

The argument uses nonemptiness of the correspondence at arbitrarily large payoff scales $m$. It applies even when the selected profiles are asymmetric.

### 7.7. Sufficiency

Suppose $X\succ_{\mathrm{FOSD}}Y$.

For finite lotteries, a strict first-order dominance comparison strictly increases the expectation of every strictly increasing utility function. To see this, list the union of the two supports as

$$
z_1<z_2<\cdots<z_k.
$$

On that support, every strictly increasing function $f$ can be written as

$$
f(z)=f(z_1)+
\sum_{j=2}^k
\bigl(f(z_j)-f(z_{j-1})\bigr)
\mathbf1_{\{z\geq z_j\}}.
$$

All coefficients in the sum are positive, and strict dominance gives a strict tail inequality at at least one of these support thresholds.

For $t>0$, use the strictly increasing utility $x\mapsto e^{tx}$. For $t<0$, use $x\mapsto-e^{tx}$. At zero, use the identity function.

These comparisons yield

$$
K_t(X)>K_t(Y)
\qquad\text{for every finite }t.
\tag{36}
$$

At the endpoints, Lemma 3 gives

$$
\min\operatorname{supp}X
\geq\min\operatorname{supp}Y
$$

and

$$
\max\operatorname{supp}X
\geq\max\operatorname{supp}Y.
$$

Both endpoint inequalities can be equalities.

Consequently,

$$
V_\mu(X)\geq V_\mu(Y)
$$

for every probability measure $\mu$, with strict inequality whenever $\mu$ assigns positive mass to finite parameters. Indeed, the score difference is nonnegative everywhere and strictly positive on the entire finite-parameter set.

In the support branch, (23) guarantees strict evaluation improvement. A dominated action must receive zero probability, establishing (LM).

In the logit branch, weak evaluation improvement and $\beta\geq0$ imply the required weak probability ordering.

Finally, independent additivity in (21) gives bracketing for both full equilibrium families. Renaming preserves the deviation laws, giving anonymity. Appendix A establishes nonemptiness under the relevant endpoint conditions.

This completes the proof of Theorem 2. $\square$

### 7.8. Domain requirements

The expected-payoff characterization uses closure under renaming and additive products.

The lottery necessity argument additionally uses the binary calibration game and the three-action games (33) at arbitrarily large payoff scales. The supplied Lean statement assumes admissibility of the three-action construction for every real scale. These games belong to the intersection of the symmetric and zero-sum domains.

Consequently, Theorem 2 also holds on every domain closed under renaming and additive products that contains all symmetric zero-sum games. The same observation applies to the strict characterizations and separation examples below, whose calibration and test games also belong to the intersection.

The identical-law tie results in §9.2 require separate test games.

## 8. An exact separation example

The lottery characterization is strictly broader than the expected-payoff characterization, even on the intersection of the symmetric and zero-sum domains.

Consider three cyclic actions and an outside action. Each cyclic action earns $3\log 2$ against the action it defeats, loses the same amount against its superior, and earns zero against itself. The outside action earns $\log 2$ against each cyclic action and zero against itself. Reverse payoffs have opposite signs.

Writing the cyclic actions as $R,B,G$ and the outside action as $O$, the bilateral payoff matrix is

$$
(\log 2)
\begin{array}{c|rrrr}
 &R&B&G&O\\ \hline
R&0&3&-3&-1\\
B&-3&0&3&-1\\
G&3&-3&0&-1\\
O&1&1&1&0
\end{array}.
$$

As in (33), each player's payoff sums the bilateral payoffs against all opponents.

This pairwise game is symmetric and zero-sum.

Choose the risk-evaluation measure and logit precision separately,

$$
\mu=\delta_1,
\qquad
\beta=1.
$$

The evaluation is therefore

$$
V_\mu(X)=K_1(X)=\log\mathbb E[e^X].
$$

Suppose all players assign probability $r/3$ to each cyclic action and $1-r$ to the outside action. Write $d=n-1$.

The one-opponent exponential moment of a cyclic action is

$$
\begin{aligned}
C(r)
&=\frac r3\left(1+8+\frac18\right)
+\frac{1-r}{2}\\
&=\frac{73}{24}r+\frac{1-r}{2}\\
&=\frac12+\frac{61}{24}r.
\end{aligned}
$$

The corresponding moment of the outside action is

$$
O(r)=2r+(1-r)=1+r.
$$

Independence makes the total exponential moments $C(r)^d$ and $O(r)^d$. Since the logit precision is one, these are also the unnormalized logit weights.

The equilibrium equations are

$$
\frac r3=\frac{C(r)^d}{3C(r)^d+O(r)^d},
$$

and

$$
1-r=\frac{O(r)^d}{3C(r)^d+O(r)^d}.
$$

Both reduce to

$$
rO(r)^d-3(1-r)C(r)^d=0.
\tag{37}
$$

At $r=3/4$,

$$
C(3/4)=\frac{77}{32},
\qquad
O(3/4)=\frac74.
$$

Since $d\geq1$, the left side of (37) is negative at $r=3/4$. At $r=1$, it equals $2^d>0$.

Continuity supplies a root satisfying

$$
\frac34<r<1.
$$

At that root,

$$
\frac r3>1-r.
$$

Every cyclic action receives greater probability than the outside action.

The ordinary expected payoffs are

$$
U_{\mathrm{cycle}}
=
-d(1-r)\log 2,
$$

$$
U_{\mathrm{outside}}
=
dr\log 2.
$$

Their difference is

$$
U_{\mathrm{outside}}-U_{\mathrm{cycle}}
=d\log 2>0.
$$

The expected-payoff advantage of the outside action is independent of the equilibrium root.

The profile therefore violates expected-payoff monotonicity. It belongs to neither the Nash family nor any ordinary logit family with nonnegative precision, even if that precision were allowed to depend on the game.

It nevertheless belongs to the full correspondence defined by $\mu=\delta_1$ and $\beta=1$. This correspondence is anonymous, brackets, is nonempty in every admissible game and satisfies even strict lottery monotonicity.

The exhibited profile also has identical strategies across players.

This is an analytic existence argument. No simulation is required.

## 9. Strict monotonicity and equal treatment of ties

### 9.1. Strict monotonicity

Consider the stronger expected-payoff requirement

$$
U_i^G(a;p)>U_i^G(b;p)
\quad\Longrightarrow\quad
p_i(a)>p_i(b).
\tag{SM}
$$

**Proposition 2 (Strict expected-payoff monotonicity).** Under anonymity, nonemptiness and bracketing, strict expected-payoff monotonicity is equivalent on each of the three domains to inclusion in a common logit family with

$$
\beta>0.
$$

**Proof.** Consider a selected profile of the binary game (3). Write $a,b$ for the probabilities of one and zero at a fixed player.

Bracket the profile with itself. In the product game, $(1,0)$ strictly improves on $(0,0)$, so strict monotonicity requires

$$
ab>b^2.
$$

This forces $b>0$. The Nash branch of Theorem 1 is therefore impossible.

The original bit comparison also requires $a>b$, excluding precision zero.

Conversely, positive precision makes the logit probability strictly increasing in an action's expected payoff, holding the common denominator fixed. $\square$

The strict lottery analogue requires

$$
X_{i,a}\succ_{\mathrm{FOSD}}X_{i,b}
\quad\Longrightarrow\quad
p_i(a)>p_i(b).
\tag{SLM}
$$

**Proposition 3 (Strict lottery monotonicity).** Under anonymity, nonemptiness and bracketing, strict lottery monotonicity is equivalent on each of the three domains to inclusion in a common risk-evaluated logit family with

$$
\boxed{\beta>0\qquad\text{and}\qquad\mu(\mathbb R)>0.}
\tag{38}
$$

Here $\mathbb R$ denotes the finite parameters embedded in $\overline{\mathbb R}$, including zero.

**Proof.** The same two-copy argument excludes support maximization and zero precision. The required stochastic dominance follows from the unit translation of the relevant deviation law.

To see why positive finite-parameter mass is necessary, consider the symmetric zero-sum pairwise game with bilateral matrix

$$
\begin{array}{c|rrrr}
 & U&D&P&B\\ \hline
U&0&1&1&-1\\
D&-1&0&1&-1\\
P&-1&-1&0&0\\
B&1&1&0&0
\end{array}.
\tag{39}
$$

At every full-support profile, action $U$ weakly improves on $D$ in every opposing state and strictly improves in some positive-probability states. For instance, strict improvement occurs when all opponents choose $U$. It therefore strictly stochastically dominates $D$.

Their payoff lotteries nevertheless have identical support extrema,

$$
\min\operatorname{supp}X_{i,U}
=
\min\operatorname{supp}X_{i,D}
=-(n-1),
$$

and

$$
\max\operatorname{supp}X_{i,U}
=
\max\operatorname{supp}X_{i,D}
=n-1.
$$

These extrema are attained when all opponents choose $B$ or all choose $P$.

Every finite-precision logit profile has full support. An evaluation concentrated entirely on the endpoints would therefore assign $U$ and $D$ equal scores, contradicting strict probability ordering.

Conversely, (36) and positive finite-parameter mass give strictly greater integrated evaluation under strict dominance. Positive precision then gives strictly greater probability. $\square$

Endpoint atoms remain permissible under strict lottery monotonicity, provided some positive probability is assigned to finite parameters.

### 9.2. Equal treatment of identical payoff laws

Equal means need not imply identical laws. Requiring equal treatment at equal means implies the condition below.

Suppose the correspondence additionally satisfies

$$
X_{i,a}\overset{d}{=}X_{i,b}
\quad\Longrightarrow\quad
p_i(a)=p_i(b).
\tag{T}
$$

The equality concerns the complete payoff laws. Equal means alone do not constitute the hypothesis.

**Proposition 4 (Identical-law ties).** On each of the two principal domains, $\mathcal D_S$ and $\mathcal D_Z$, suppose $S$ is anonymous, nonempty and satisfies bracketing.

Then the following statements hold.

1. Expected-payoff monotonicity together with (T) is equivalent to inclusion in one ordinary logit family with finite precision $\beta\geq0$.

2. Lottery monotonicity together with (T) is equivalent to inclusion in one risk-evaluated logit family with a common probability measure $\mu$ and finite precision $\beta\geq0$. Endpoint masses are permitted.

**Proof.** The argument uses replicated actions and binary payoff laws.

#### Binary payoff laws

Call a profile **undominated on its support** if no supported action is strictly first-order stochastically dominated by another available action.

Consider a game in which player $i$'s possible payoffs lie in

$$
\{b_i,b_i+1\}.
$$

A supported action that is undominated must maximize the probability of the upper payoff. Otherwise, an action with a greater probability of that payoff would strictly stochastically dominate it.

All supported actions consequently induce identical binary payoff laws. Condition (T) requires equal probabilities across them.

#### Replicated actions

Construct three action types, called red, blue and green, and replicate them with multiplicities

$$
m_R=1,\qquad m_B=N,\qquad m_G=N^2,
\qquad N=4n+1.
$$

Payoffs depend only on the action types. Copies of a given type always have the same payoff law. Thus every copy of a supported type receives the same positive probability.

Let $K_i$ denote the set of types supported by player $i$. Under undominated support and (T), every supported copy receives a common probability $c_i>0$, including copies of different supported types.

Normalization gives

$$
c_i\sum_{k\in K_i}m_k=1.
$$

Consequently, the total probability assigned to a supported type $k$ is

$$
\Pr_i(k)
=
m_kc_i
=
\frac{m_k}{\displaystyle\sum_{\ell\in K_i}m_\ell}.
$$

The unequal multiplicities force concentration on one supported type. Specifically, choose the supported type with the largest multiplicity.

If green is supported, the probability assigned to other types is at most

$$
\frac{1+N}{N^2}\leq\frac2N.
$$

If green is unsupported and blue is supported, the corresponding bound is $1/N$. If only red is supported, the probability of departing from red is zero.

Therefore each player has a supported modal type $y_i$ satisfying

$$
\Pr(\text{player }i\text{ departs from }y_i)
\leq\frac2N.
$$

A union bound gives

$$
\Pr(\text{all players choose their modal types})
\geq1-\frac{2n}{N}>\frac12.
\tag{40}
$$

This is approximate concentration. The modal types may differ across players, and the argument does not require any player to choose a type with certainty.

#### A symmetric test game

For the symmetric domain, construct a binary-payoff game in which a player earns one by choosing the winning reply and zero otherwise.

The winning reply is determined by the opponents' action types.

- Choose blue if some opponent chooses red.
- Choose green if no opponent chooses red but some opponent chooses blue.
- Choose red otherwise.

This rule is symmetric and has no pure equilibrium.

If anyone chooses red in a putative equilibrium, every opponent must choose blue, making red an incorrect reply. If nobody chooses red, nobody can correctly choose blue. An all-green profile then makes red the winning reply.

At every pure type profile, some losing player therefore has a winning unilateral deviation.

#### A zero-sum test game

For the zero-sum domain, designate two distinct active players. One prefers matching their types and the other prefers mismatching.

Pay the first player one and the second minus one when their types match, and pay both zero otherwise. All additional players receive zero.

This game is zero-sum and also has no pure equilibrium. When the types match, the second player can improve by changing type. When they differ, the first player can improve by matching.

For the first active player the two payoff levels are zero and one. For the second they are minus one and zero. The remaining players have constant payoffs, which also satisfy the binary-support condition.

#### The contradiction

In either construction, the modal type profile $y$ admits a losing player $i$ with a winning unilateral deviation.

On the event in (40), the deviation yields the upper payoff and the supported modal action yields the lower payoff. Outside that event, the difference between their upper-payoff indicators is bounded below by $-1$.

Writing $E$ for the all-modal event, the deviation's advantage in upper-payoff probability is therefore at least

$$
\Pr(E)-\Pr(E^c)=2\Pr(E)-1>0.
$$

It strictly stochastically dominates a supported action, contradicting undominated support.

Every Nash profile has undominated support. The same holds for a profile satisfying (24) under an evaluation satisfying (23), by strict improvement of that evaluation under first-order stochastic dominance.

Both global support branches are consequently excluded by nonemptiness on the respective replicated test game.

Every ordinary or risk-evaluated logit family automatically satisfies (T), since identical payoff laws receive identical evaluations and hence identical response probabilities. The corresponding monotonicity properties follow from Theorems 1 and 2. This establishes the converses. $\square$

The supplied formalization establishes these tie conclusions separately on the symmetric and zero-sum domains. The two test games used above satisfy their respective domain conditions. The corresponding tie conclusion for the intersection is outside the supplied result.

## 10. Repetition alone

A weaker product requirement allows arbitrary positive finite repetitions of a single game, including independently chosen selections in each copy and arbitrary parenthesizations of the products.

More precisely, begin with any nonempty finite collection of copies of the same admissible game $G$, choosing a potentially different member of $S(G)$ at each copy. Combine them through any finite binary tree of additive products. The repetition requirement asks that the resulting independent product profile be selected in the resulting game.

Full bracketing implies this requirement by induction on the product tree.

**Proposition 5 (Insufficiency of repetition).** On each of the three domains, repetition alone is insufficient for either common-parameter characterization, even under anonymity, strict expected-payoff monotonicity, strict lottery monotonicity and equal treatment of identical payoff laws.

**Proof.** Define the precision of a game by

$$
\beta(G)=
\begin{cases}
1,&\text{if every player's menu size is a power of two},\\
2,&\text{otherwise}.
\end{cases}
\tag{41}
$$

Here one counts as a power of two.

Select every ordinary logit equilibrium at precision $\beta(G)$.

This correspondence is anonymous and nonempty. It satisfies strict expected-payoff monotonicity, strict lottery monotonicity and equal treatment of identical payoff laws.

A product of positive integers is a power of two exactly when every factor is a power of two. Consequently, every repeated product of a single game retains that game's precision.

The logit product formula then establishes the repetition requirement for every choice of selected profiles at the leaves of the product and every parenthesization.

However, the binary game (3) has precision one. A three-action version with one high action and two copies of the low action has precision two.

Both games are symmetric and zero-sum. In each, comparing the high action with a particular low action gives a unit translation of the payoff law. Their log odds therefore identify incompatible precisions.

Since all selected profiles have full support, neither support branch can accommodate these unit comparisons. Since every evaluation in (20) respects unit translations, neither common-precision logit branch can accommodate both comparisons.

Failure of full bracketing can also be seen directly. Let $p$ be a selected profile of the binary game and $q$ a selected profile of the ternary game.

The product game has six actions per player, so its prescribed precision is two. Holding an arbitrary ternary action $c$ fixed, the independent product profile gives odds

$$
\frac{(p\otimes q)_i(1,c)}
     {(p\otimes q)_i(0,c)}
=
\frac{p_i(1)q_i(c)}{p_i(0)q_i(c)}
=e.
$$

The corresponding expected-payoff improvement in the product game is one. Its prescribed precision therefore requires odds $e^2$.

Thus the product profile cannot be selected.

The correspondence violates full bracketing and both common-parameter restrictions. $\square$

### 10.1. A sufficient weakening of bracketing for expected payoffs

The counterexample leaves open the possibility of weaker cross-game requirements that suffice.

For the expected-payoff characterization, one can supplement repetition by requiring bracketing of every admissible game with the binary calibration game. The following argument is supplementary to the supplied Lean development.

**Proposition 6 (Repetition with binary calibration).** Assume the domain contains the calibration game, is closed under player renaming and the relevant additive products, and the correspondence is anonymous and nonempty.

Suppose $S$ satisfies expected-payoff monotonicity (M) throughout the domain. Require independent repetition as above, together with

$$
p\in S(G),\quad q\in S(G_{\mathrm{bit}})
\quad\Longrightarrow\quad
p\otimes q\in S(G\oplus G_{\mathrm{bit}})
$$

for every admissible $G$, where $G_{\mathrm{bit}}$ denotes game (3).

Then the expected-payoff restriction (2) holds.

**Proof.** Fix an observed binary comparison, with probabilities $a,b$ for the high and low bits. By (M),

$$
a\geq b,\qquad a+b=1.
$$

Anonymity allows this same calibration comparison to be realized at any specified player.

If $b=0$, suppose an observation has a positive payoff advantage $x>0$ against a supported action of probability $s>0$. Repeat that observation $m$ times with $mx>1$, then append the reversed binary comparison.

The resulting payoff advantage is $mx-1>0$, but the corresponding probabilities are zero and $s^ma>0$. This contradicts (M). Hence every supported action maximizes over the full menu.

If $b>0$, appending sufficiently many binary comparisons establishes full support exactly as in §4.3. In particular, for an observation with payoff difference $x$ and probabilities $r,s$, where $s>0$, choose $m$ with $x+m>0$. The resulting comparison gives

$$
ra^m\geq sb^m>0.
$$

Define

$$
\beta=\log a-\log b\geq0.
$$

For an arbitrary observation with payoff difference $x$ and log odds $y$, repetition supplies $(mx,my)$ for every positive integer $m$. Appending copies of the binary comparison in either orientation then supplies

$$
(mx-k,\;my-k\beta)
$$

for any integer $k$.

For $k>0$, append $k$ reversed binary comparisons. For $k<0$, append $-k$ forward binary comparisons. For $k=0$, no additional comparison is needed.

These are precisely the comparisons needed in the integer approximation argument of §4.3, with reference payoff gap one. That argument gives

$$
\beta x\leq y.
$$

Applying it to the reversed observation gives the opposite inequality. Hence

$$
y=\beta x
$$

for every observation. Normalization establishes the common logit formula.

Thus the expected-payoff restriction follows under this weaker collection of product requirements. $\square$

The monotonicity hypothesis is essential. The correspondence selecting every mixed profile satisfies anonymity, nonemptiness, repetition and even full bracketing. It violates (M) and both branches of (2), as can be seen by selecting a profile concentrated on the low bit in game (3).

## 11. Statewise payoff comparisons

Another possible interpretation compares payoffs separately in each opposing state.

Suppose a response must assign weakly greater probability to an action that weakly improves payoffs at every positive-probability realization, with strict probability improvement when some such realization gives a strict payoff improvement.

Formally, for every selected profile, player and pair of actions, suppose that

$$
u_i^G(a,x_{-i})\geq u_i^G(b,x_{-i})
$$

whenever $P_p(x)>0$. The requirement is then

$$
p_i(a)\geq p_i(b),
$$

with strict inequality if the payoff inequality is strict at some $x$ with $P_p(x)>0$.

This condition does not recover the lottery characterization.

### 11.1. A response based on transformed probabilities

Consider the transformed probabilities

$$
\widehat p_j(a)=
\frac{p_j(a)^2}{\sum_c p_j(c)^2}.
\tag{42}
$$

Select all profiles satisfying the ordinary precision-one logit equation using expected payoffs computed against $\widehat p_{-i}$,

$$
p_i(a)=
\frac{\exp\!\left(U_i^G(a;\widehat p)\right)}
{\displaystyle\sum_c
\exp\!\left(U_i^G(c;\widehat p)\right)}.
\tag{43}
$$

This correspondence is nonempty by continuity and the fixed-point argument. The denominator in (42) is always positive because each player's probabilities sum to one.

Every selected profile has full support, and the transformed probabilities preserve that support. Statewise improvements therefore produce the required probability comparisons.

The transformation also commutes with independent products. Indeed,

$$
\begin{aligned}
\widehat{(p\otimes q)}_i(a,b)
&=
\frac{p_i(a)^2q_i(b)^2}
{\displaystyle\sum_{c,d}p_i(c)^2q_i(d)^2}\\
&=\widehat p_i(a)\widehat q_i(b).
\end{aligned}
$$

It commutes with player renaming as well. Hence the correspondence is anonymous and brackets.

### 11.2. An exact failure of lottery monotonicity

Consider a symmetric zero-sum pairwise game with bilateral payoff matrix

$$
\frac{\log2}{n-1}
\begin{pmatrix}
0&8&-9&-9&-1&16\\
-8&0&1&1&9&17\\
9&-1&0&0&0&-39\\
9&-1&0&0&0&-39\\
1&-9&0&0&0&1\\
-16&-17&39&39&-1&0
\end{pmatrix}.
\tag{44}
$$

Label the actions $A,B,C,D,E,F$. Let every player use

$$
p=\frac17(2,1,1,1,1,1).
$$

The transformed probabilities are

$$
\widehat p=\frac19(4,1,1,1,1,1).
$$

Writing $M$ for the integer matrix in (44), direct multiplication gives

$$
M(4,1,1,1,1,1)^\top
=
(5,-4,-4,-4,-4,-4)^\top.
$$

Against these transformed probabilities, the expected payoff vector, after summing over the $n-1$ opponents, is

$$
\frac{\log2}{9}(5,-4,-4,-4,-4,-4).
$$

The transformed expected payoff difference between $A$ and every other action is $\log2$. The precision-one logit response therefore assigns twice as much probability to $A$ as to each other action, reproducing $p$.

Under the actual probabilities, however, the one-opponent payoff law of $B$ equals that of $A$ shifted upward by $\log2/(n-1)$.

This identity can be checked directly. In units of $\log2/(n-1)$, represent the probability vector $p$ by seven equally weighted observations, repeating the first column twice. Sorting the payoffs in the two rows gives

$$
\begin{aligned}
A&:\quad(-9,-9,-1,0,0,8,16),\\
B&:\quad(-8,-8,0,1,1,9,17).
\end{aligned}
$$

The second sorted list is exactly the first plus one.

Independence across opponents makes the distributional shifts add. Consequently,

$$
X_{i,B}\overset{d}{=}X_{i,A}+\log2.
\tag{45}
$$

Thus $B$ strictly stochastically dominates $A$, while

$$
p_i(B)=\frac17<\frac27=p_i(A).
$$

The profile violates lottery monotonicity and expected-payoff monotonicity.

Every evaluation in (20) respects translations by arbitrary constants. In particular,

$$
V_\mu(X_{i,B})=V_\mu(X_{i,A})+\log2.
$$

Consequently, this same profile violates both the support and logit restrictions for every such evaluation and every nonnegative logit precision.

The example works for every $n\geq2$, and the exhibited profile has identical strategies across players.

## 12. Population size and boundary cases

### 12.1. Population size

Products preserve the player set. The axioms therefore compare games within a fixed population.

For each population size $n\geq2$, assign precision $n$ to every admissible game with that population.

Each resulting correspondence is anonymous, brackets and satisfies strict expected-payoff monotonicity.

The binary calibration game identifies precision $n$ within its population. Two different population sizes consequently identify different precisions.

Even allowing a common evaluation of risk satisfying

$$
V(X+1)=V(X)+1
$$

cannot reconcile these observations. The unit comparison would identify the same common precision with two different population sizes. The positive probability assigned to the low bit also excludes support maximization under such an evaluation.

Cross-population identification requires an additional condition linking behavior across player sets.

### 12.2. The one-player boundary

With one player, a pure deviation replaces the sole random coordinate. Every deviation lottery is therefore deterministic.

Expected-payoff monotonicity and lottery monotonicity coincide. Under bracketing, either condition gives the ordinary expected-payoff restriction through the player-specific scalar argument.

Conversely, the ordinary expected-payoff restriction implies either monotonicity condition.

Every one-player zero-sum game has identically zero payoffs. Every mixed strategy in such a game is a Nash equilibrium.

### 12.3. Summary of the qualifications

Unless otherwise indicated, the population is fixed with $n\geq2$, the correspondence is nonempty and anonymous, and full bracketing is imposed.

| Behavioral requirement | Resulting restriction | Domain |
|---|---|---|
| Expected-payoff monotonicity | Nash or common logit with $\beta\geq0$ | All three |
| Strict expected-payoff monotonicity | Common logit with $\beta>0$ | All three |
| Lottery monotonicity | Common evaluated support with no endpoint atoms, or common evaluated logit with $\beta\geq0$ | All three |
| Strict lottery monotonicity | Common evaluated logit with $\beta>0$ and $\mu(\mathbb R)>0$ | All three |
| Expected-payoff monotonicity and identical-law ties | Common ordinary logit with $\beta\geq0$ | Symmetric and zero-sum separately |
| Lottery monotonicity and identical-law ties | Common evaluated logit with $\beta\geq0$ | Symmetric and zero-sum separately |
| Expected-payoff monotonicity without anonymity | Player-specific best response or personal logit | All three |
| Repetition replacing full bracketing | Common-parameter conclusions can fail | All three |
| Expected-payoff monotonicity with repetition and binary calibration | Nash or common logit with $\beta\geq0$ | All three, supplementary result |
| Statewise comparisons replacing monotonicity | Both common restrictions can fail | All three |

Each equilibrium characterization in the table is by inclusion in the specified family.

# Part IV. Technical appendices

## Appendix A. Fixed points and equilibrium existence

### A.1. A finite-simplex fixed-point theorem

The existence arguments use the following form of Brouwer's fixed-point theorem.

**Lemma A.1.** Let $J$ be a finite, nonempty coordinate set and let

$$
\Delta(J)=
\left\{x\in\mathbb R^J:
x_j\geq0,\ \sum_{j\in J}x_j=1\right\}.
$$

Every continuous map

$$
f:\Delta(J)\longrightarrow\Delta(J)
$$

has a fixed point.

The supplied Lean development derives this conclusion through a Scarf-style combinatorial argument. The boundary conditions in the finite construction are essential.

Readers who accept Brouwer's theorem may proceed directly to §A.5. Sections A.2–A.4 reconstruct the finite and compactness arguments underlying the formal development.

### A.2. Rankings, boundary vertices and coloring

Begin with a finite, nonempty collection of ordinary vertices representing simplex points.

Adjoin one distinct boundary vertex $d_j$ for every coordinate $j\in J$.

For each coordinate $i$, assign an ordinary vertex $x$ the value

$$
w_i(x)=x_i.
$$

Assign boundary vertices the values

$$
w_i(d_j)=
\begin{cases}
-1,&i=j,\\
2,&i\neq j.
\end{cases}
\tag{A1}
$$

Refine each coordinate's ordering of these values to an injective ranking $R_i$, breaking ties by a fixed enumeration of the finite vertex set and preserving all strict comparisons of the original values.

The resulting rankings satisfy two boundary conditions.

1. The vertex $d_i$ is strictly lowest in coordinate $i$.
2. Every other boundary vertex $d_j$, with $j\neq i$, is strictly above every ordinary vertex in coordinate $i$.

Color the boundary vertex $d_j$ by $j$.

Color each ordinary simplex point $x$ by some coordinate $i$ satisfying

$$
x_i\leq f_i(x).
\tag{A2}
$$

Such a coordinate exists because $x$ and $f(x)$ both have total mass one.

A set $S$ of vertices is called **dominant** if, for every available vertex $y$, there exists a coordinate $i$ such that

$$
R_i(y)\leq R_i(x)
\qquad\text{for every }x\in S.
$$

For nonempty $S$, this says that no available vertex lies strictly above all of the set's coordinate minima. Equivalently, for every vertex $y$, there exists a coordinate $i$ such that

$$
R_i(y)\leq \min_{x\in S}R_i(x).
$$

Since the rankings are injective, each coordinate has a unique minimizing vertex in a nonempty set.

Every member of a dominant set is a minimizing vertex for some coordinate. Applying dominance to that member establishes this claim.

Dominance is also inherited by subsets, since an inequality holding against every member of a set continues to hold against every member of a subset.

### A.3. The parity argument

Write $k=|J|$. A cell is a dominant set of $k$ vertices.

Fix a color $i_0$. Consider faces consisting of $k-1$ vertices whose colors are exactly the colors other than $i_0$. A face and a cell are incident if adding one vertex to the face produces the cell.

The proof counts these incidences modulo two.

#### Interior faces

A dominant face containing an ordinary vertex has exactly two extensions to a cell.

To understand this, let $m_i$ be the minimizing vertex of the face in coordinate $i$. Every vertex of the face appears among these minima.

Since there are $k$ coordinates and $k-1$ vertices, exactly two distinct coordinates share a minimizing vertex, and all other minima are distinct.

Suppose $i,j$ are the two coordinates with the shared minimum.

A vertex $y$ is *eligible at coordinate $i$* if

$$
R_h(m_h)<R_h(y)
\qquad\text{for every }h\neq i.
$$

The boundary vertex $d_i$ is eligible because the face contains an ordinary vertex and (A1) makes $d_i$ rank above every ordinary vertex in coordinates other than $i$.

Among all eligible candidates, choose the vertex $y$ ranked highest in coordinate $i$. Dominance of the face ensures that

$$
R_i(y)\leq R_i(m_i).
$$

Indeed, eligibility prevents any other coordinate from witnessing dominance for $y$.

The candidate lies outside the face. Otherwise, minimality and injectivity would imply $y=m_i=m_j$, contradicting eligibility at coordinate $j$'s retained minimum.

Adding $y$ produces a dominant cell. A vertex that fails eligibility is already weakly below a retained minimum in some other coordinate. A vertex satisfying eligibility is weakly below $y$ in coordinate $i$, by maximality.

The same construction applies to coordinate $j$.

The two extensions are distinct. A candidate eligible at $j$ lies strictly above the old minimum in coordinate $i$, whereas a candidate eligible at $i$ lies weakly below that minimum.

It remains to establish that these constructions exhaust all dominant extensions.

Suppose $y$ extends the face to a dominant cell. The $k$ coordinate minima of the extended cell must cover all $k$ vertices, so they form a bijection between coordinates and vertices.

The new vertex $y$ must therefore become the minimum in exactly one coordinate, say $i$. The former minimum $m_i$ must remain a minimum in some other coordinate $j$, which implies that $m_i=m_j$ in the original face. All other coordinate minima are retained, so $y$ is eligible at $i$.

Now let $z$ be any other candidate eligible at $i$. Dominance of the extended cell must be witnessed for $z$ in coordinate $i$, since $z$ lies strictly above every retained minimum in the other coordinates. Hence

$$
R_i(z)\leq R_i(y).
$$

Thus every dominant extension changing coordinate $i$ maximizes the ranking at $i$ among eligible candidates. Injectivity makes this maximizer unique.

The only possible changed coordinates are the two sharing the original minimum. Each admits exactly one extension.

Thus every incident interior face belongs to exactly two cells.

#### The exceptional boundary face

The only face containing exclusively boundary vertices and omitting color $i_0$ is

$$
S_0=\{d_j:j\neq i_0\}.
$$

This face has exactly one extension to a dominant cell.

The extending vertex is the highest-ranked ordinary vertex in coordinate $i_0$. Every ordinary vertex is weakly below it in that coordinate. Every boundary vertex is lowest in its own coordinate, so the extended set is dominant.

Conversely, any dominant extension must contain that particular ordinary vertex. The other coordinates already contain their lowest-ranked boundary vertices, which forces the required comparison with the highest-ranked ordinary vertex to occur in coordinate $i_0$.

The missing boundary vertex $d_{i_0}$ cannot supply the extension, since it ranks strictly below every ordinary vertex in coordinate $i_0$. Among ordinary vertices, injectivity leaves only the highest-ranked one.

This exceptional boundary incidence contributes one to the parity count.

#### Counting by cells

Suppose no dominant cell is fully colored.

Every cell incident to a face omitting $i_0$ then contains all colors other than $i_0$, with exactly one of those colors repeated.

Deleting either vertex of the repeated color produces an incident face. Deleting any other vertex loses one of the required colors. Every incident cell therefore contributes exactly two incidences.

Counting by faces gives an odd total, because the exceptional boundary face contributes one and every other incident face contributes two. Faces without incident cells contribute zero.

Counting by cells gives an even total.

The contradiction establishes the existence of a fully colored dominant cell.

### A.4. From a finite cell to a fixed point

Let $S$ be a fully colored dominant cell. It contains an ordinary vertex. Otherwise, it would consist of all boundary vertices, and every ordinary vertex would lie strictly above all coordinate minima, contradicting dominance.

For each coordinate $i$, let $b_i$ be its minimizing vertex in $S$, and define

$$
m_i=\max\{0,w_i(b_i)\}.
$$

The vector $m$ has three properties.

First,

$$
0\leq m_i\leq1.
$$

To see the upper bound, compare $b_i$ with any ordinary vertex in $S$. Preservation of strict coordinate comparisons under ranking refinement implies that $w_i(b_i)$ is weakly below that ordinary vertex's coordinate value.

Second, every ordinary test point $y$ satisfies

$$
y_i\leq m_i
$$

for at least one coordinate $i$. This follows from dominance and preservation of the original strict coordinate comparisons under ranking refinement.

Third, for each coordinate $i$, there is an ordinary witness $v^i\in S$ satisfying

$$
m_j\leq v^i_j
\quad\text{for every }j,
\qquad
m_i\leq f_i(v^i).
\tag{A3}
$$

To see the third property, first observe that every ordinary vertex in the cell lies weakly above $m$ coordinatewise.

Now consider the vertex in the fully colored cell carrying color $i$.

If it is ordinary, use it as the witness and apply (A2). If it is $d_i$, then $m_i=0$, so any ordinary vertex in the cell supplies the required witness.

Compactness extends these properties from finite test sets to the whole simplex.

More explicitly, consider the compact space of tuples

$$
\left(m,(v^i)_{i\in J}\right)
\in
[0,1]^J\times\Delta(J)^J.
$$

The witness inequalities (A3) define a closed subset. For every test point $y$, the condition that $y_i\leq m_i$ for some coordinate $i$ is also closed, since the coordinate set is finite.

The finite construction shows that every finite collection of these constraints is simultaneously satisfiable. If necessary, include an arbitrary ordinary point to make the finite test set nonempty. Compactness gives a single tuple satisfying them all.

The witnesses imply

$$
\sum_i m_i\leq1.
$$

If the sum were strictly below one, set

$$
\varepsilon=\frac{1-\sum_i m_i}{k}>0.
$$

Then $y_i=m_i+\varepsilon$ would define a simplex point strictly above every bound, contradicting the second property.

Thus

$$
\sum_i m_i=1.
$$

Each witness dominates $m$ coordinatewise and belongs to the simplex, so every witness equals $m$. Equation (A3) now yields

$$
m_i\leq f_i(m)
$$

for every coordinate. Both vectors have total mass one, so

$$
f(m)=m.
$$

This proves Lemma A.1. $\square$

### A.5. Continuous responses in finite games

A distribution $z$ on pure profiles parametrizes a single simplex,

$$
z\in\Delta\left(\prod_i A_i^G\right).
$$

Its marginals determine a mixed-strategy profile $p(z)$,

$$
p_i(z)(a)=\sum_{x:x_i=a}z(x).
$$

Payoff calculations use the independent product of these marginals. The auxiliary distribution $z$ may initially be correlated.

Let $R(z)$ be a mixed-strategy response profile whose individual action probabilities are continuous in $z$.

Define

$$
T(z)(x)=\prod_i R_i(z)(x_i).
$$

This is a continuous self-map of the joint simplex. By Lemma A.1, it has a fixed point $z^\ast$.

Taking marginals of the independent product gives

$$
p_i(z^\ast)(a)=R_i(z^\ast)(a)
$$

for every player and action.

For ordinary logit responses, take

$$
R_i(z)(a)=
\frac{\exp\!\left(\beta U_i^G(a;p(z))\right)}
{\displaystyle\sum_b\exp\!\left(\beta U_i^G(b;p(z))\right)}.
$$

Expected payoffs are continuous in the mixed probabilities, and the denominator is strictly positive. The fixed point therefore supplies a logit equilibrium.

The same argument establishes existence for arbitrary finite player-specific precisions $\beta_i$, replacing the common $\beta$ in each player's equation.

It also establishes existence for the transformed-probability responses in §11.

### A.6. Nash existence through large precisions

Suppose a profile $p$ satisfies a logit response at precision $\beta$ to a score array $W_i(a)$.

The odds formula gives

$$
p_i(a)=e^{\beta(W_i(a)-W_i(b))}p_i(b).
$$

Writing

$$
z=\beta(W_i(a)-W_i(b)),
$$

the inequality $z\leq e^z$ yields

$$
\begin{aligned}
\beta(W_i(a)-W_i(b))p_i(b)
&=zp_i(b)\\
&\leq e^zp_i(b)\\
&=p_i(a)\\
&\leq1.
\end{aligned}
\tag{A4}
$$

For ordinary expected payoffs, choose logit equilibria with positive precisions tending to infinity. Compactness supplies a convergent subsequence with limit $p^\ast$.

Dividing (A4) by the positive precision and passing to the limit gives

$$
\bigl(U_i^G(a;p^\ast)-U_i^G(b;p^\ast)\bigr)p_i^\ast(b)
\leq0.
$$

Consequently,

$$
p_i^\ast(b)>0
\quad\Longrightarrow\quad
U_i^G(a;p^\ast)\leq U_i^G(b;p^\ast)
$$

for every available deviation $a$.

Thus $p^\ast$ is a Nash equilibrium.

The formal development uses an equivalent compactness argument through simultaneous continuous inequalities. For continuous functions on a compact set, the hypothesis is

$$
\forall \beta\ge 0\quad\exists z\quad\forall k,\quad \beta f_k(z)\le 1.
$$

The point may depend on the multiplier. The conclusion gives one point satisfying all inequalities $f_k(z)\le 0$ simultaneously.

### A.7. Existence with risk evaluations

An additional continuity issue arises for the evaluations in (20). The minimum and maximum of a lottery's support can change discontinuously when an opposing action loses its last positive probability.

The fixed-point construction temporarily replaces the two endpoint evaluations by the extrema over **all possible opposing profiles**.

Equivalently, let $q$ be the uniform mixed profile of the game, which has full support, and define

$$
\widetilde K_t(i,a;p)=
\begin{cases}
K_t(X_{i,a}^G(q)),
&t\in\{-\infty,+\infty\},\\
K_t(X_{i,a}^G(p)),
&t\in\mathbb R.
\end{cases}
$$

Every finite risk parameter continues to use the actual mixed-strategy probabilities.

Define the auxiliary evaluated payoff

$$
\widetilde V_\mu(i,a;p)
=
\int_{\overline{\mathbb R}}
\widetilde K_t(i,a;p)\,d\mu(t).
$$

The modified scores are continuous in the mixed profile for each fixed risk parameter. At finite parameters, this follows from continuity of the probabilities and positivity of exponential moments. At the endpoints, the auxiliary scores are constant in $p$.

For each fixed profile, the modified score is Borel measurable in $t$. It differs from the continuous original score function only at two measurable singletons. In particular, the possible loss of continuity in $t$ at the endpoints causes no measurability problem.

The modified scores also admit a common bound determined by the game's finite payoff range. More explicitly, put

$$
L_{i,a}=\min\operatorname{supp}X_{i,a}^G(q),
\qquad
H_{i,a}=\max\operatorname{supp}X_{i,a}^G(q).
$$

Since $q$ has full support, every payoff realization possible under any $p$ belongs to the set of realizations possible under $q$. Hence

$$
L_{i,a}\leq\widetilde K_t(i,a;p)\leq H_{i,a}
$$

for every $p,t$.

Bounded convergence therefore gives continuity of the integrated evaluation in the mixed profile.

For logit responses, the resulting fixed point has full support. At that point, the auxiliary extrema coincide with the actual support extrema, so the original economic response equations hold.

This establishes existence of risk-evaluated logit equilibria for every Borel probability measure $\mu$ on the extended parameter interval and every finite precision.

For support maximization, suppose $\mu$ assigns zero mass to both endpoints. The modification then leaves the integrated evaluation unchanged at every profile. In particular, the actual evaluated payoffs are continuous at profiles with incomplete support.

The compactness argument of §A.6 applies with

$$
W_i(a)=V_\mu(X_{i,a}^G(p)).
$$

It supplies a profile satisfying (24).

Together with the endpoint obstruction in §7.6, this establishes the precise endpoint restriction needed for the full support-maximization family to be nonempty throughout the domains under consideration.

### A.8. Identical-strategy selections in symmetric games

For symmetric games, the fixed-point construction can instead be carried out on the simplex of common strategies.

Let $A$ be the common action set and $s\in\Delta(A)$. Write $p(s)$ for the profile with

$$
p_i(s)=s
$$

for every player.

At such a profile, equivariance of payoffs and invariance of the profile distribution under player permutations imply

$$
X_{i,a}^G(p(s))
\overset{d}{=}
X_{j,a}^G(p(s))
$$

for every pair of players $i,j$ and every action $a$.

A fixed point of one representative player's response on $\Delta(A)$ therefore satisfies every player's response condition.

For risk-evaluated logit responses, the auxiliary endpoint construction remains available, and full support at the fixed point restores the actual evaluation.

The compactness argument for Nash and evaluated support equilibria also stays inside the set of identical strategies.

Consequently, in every symmetric game, each of the following full equilibrium families contains an identical-strategy profile.

- Ordinary Nash equilibria.
- Ordinary logit equilibria at any fixed finite precision.
- Risk-evaluated support equilibria for measures with no endpoint atoms.
- Risk-evaluated logit equilibria for arbitrary probability measures on the extended parameter interval and any fixed finite precision.

Moreover, on a domain consisting entirely of symmetric games, retaining only the identical-strategy members of any such family preserves anonymity and bracketing. Independent products of identical strategies are identical across players.

The necessity arguments in Parts I and III continue to allow asymmetric selections.

## Appendix B. Independent repetition and stochastic dominance

This appendix proves Lemma 1.

Let $X,Y$ be finite lotteries satisfying

$$
K_t(X)-K_t(Y)\geq g>0
$$

for every $t\in\overline{\mathbb R}$.

Write

$$
\varepsilon=\frac g4,
$$

and denote the means by $m_X,m_Y$, the support maxima by $h_X,h_Y$, and the support minima by $l_X,l_Y$.

The comparisons at zero and the two endpoints give

$$
m_X\geq m_Y+4\varepsilon,
$$

$$
h_X\geq h_Y+4\varepsilon,
\qquad
l_X\geq l_Y+4\varepsilon.
\tag{B1}
$$

We will obtain a single sufficiently large repetition count for every threshold.

### B.1. Central thresholds

Consider a threshold $ms$ with

$$
m_Y+\varepsilon\leq s\leq m_X-\varepsilon.
$$

The variance of a sum of $m$ independent copies is $m$ times the original variance.

Chebyshev's inequality gives

$$
\Pr(Y^{(m)}\geq ms)
\leq
\frac{\operatorname{Var}(Y)}{m\varepsilon^2}.
$$

Similarly,

$$
\Pr(X^{(m)}\leq ms)
\leq
\frac{\operatorname{Var}(X)}{m\varepsilon^2}.
$$

For all sufficiently large $m$,

$$
\Pr(Y^{(m)}\geq ms)
\leq\frac12
\leq\Pr(X^{(m)}>ms).
\tag{B2}
$$

The required lower bound on $m$ is independent of $s$.

### B.2. Upper thresholds

Suppose

$$
s\geq m_Y+\varepsilon
$$

and the central estimate no longer applies, so

$$
s>m_X-\varepsilon.
$$

When $s>h_Y$, the upper tail of $Y^{(m)}$ is zero and the comparison is immediate.

It remains to consider

$$
m_X-\varepsilon<s\leq h_Y.
$$

Write

$$
M_X(t)=\mathbb E[e^{tX}]
$$

and define the exponentially tilted law by

$$
\Pr_t(X=x)=
\frac{e^{tx}\Pr(X=x)}{M_X(t)}.
$$

Its mean is

$$
m_X(t)=
\frac{\mathbb E[Xe^{tX}]}{M_X(t)}.
$$

The tilted mean is continuous in $t$, satisfies $m_X(0)=m_X$, and converges to $h_X$ as $t\to+\infty$. The last assertion follows directly from finite support by dividing numerator and denominator by $e^{th_X}$.

Our target mean satisfies

$$
m_X+\varepsilon<s+2\varepsilon
\leq h_Y+2\varepsilon<h_X.
$$

Choose $t>0$ so that

$$
m_X(t)=s+2\varepsilon.
\tag{B3}
$$

The relevant tilts can be chosen with a common positive lower bound $t_0$.

Indeed, if the upper-threshold region is nonempty, select $t_0>0$ with $m_X(t_0)=m_X+\varepsilon$. Continuity and convergence to $h_X$ then supply a solution of (B3) in $[t_0,\infty)$ for every admissible target. If the region is empty, no tilt is required.

The tilted lottery has the same support as $X$, so

$$
\operatorname{Var}_t(X)\leq(h_X-l_X)^2.
$$

Moreover, tilting a sum of independent copies gives the sum of independent copies of the tilted lottery. This follows from factorization of the joint exponential weight and the corresponding normalizing constant.

Consequently, for all sufficiently large $m$, uniformly over the relevant tilts, Chebyshev's inequality gives

$$
\Pr_t\!\left(
\left|X^{(m)}-m(s+2\varepsilon)\right|
<m\varepsilon
\right)\geq\frac12.
$$

In particular,

$$
\Pr_t\bigl(ms<X^{(m)}<m(s+3\varepsilon)\bigr)
\geq\frac12.
$$

Undoing the tilt gives

$$
\begin{aligned}
\Pr(X^{(m)}>ms)
&\geq
M_X(t)^m
\mathbb E_t\!\left[
e^{-tX^{(m)}}
\mathbf1_{\{ms<X^{(m)}<m(s+3\varepsilon)\}}
\right]\\
&\geq
\frac{M_X(t)^m}
{2e^{tm(s+3\varepsilon)}}.
\end{aligned}
\tag{B4}
$$

The exponential Markov inequality gives

$$
\Pr(Y^{(m)}\geq ms)
\leq
\frac{M_Y(t)^m}{e^{tms}}.
\tag{B5}
$$

The entropic gap at $t>0$ implies

$$
\log M_X(t)-\log M_Y(t)\geq4t\varepsilon.
$$

Therefore the lower bound in (B4) is at least the upper bound in (B5) whenever

$$
e^{tm\varepsilon}\geq2.
$$

The common lower bound $t\geq t_0>0$ makes this condition uniform over all relevant upper thresholds. For example, it suffices to require $t_0m\varepsilon\geq1$.

Together with (B2), we have established that, for all sufficiently large $m$,

$$
\Pr(Y^{(m)}\geq ms)
\leq
\Pr(X^{(m)}>ms)
\tag{B6}
$$

for every $s\geq m_Y+\varepsilon$.

### B.3. Lower thresholds and atoms

For finite parameters,

$$
K_t(-X)=-K_{-t}(X),
$$

with the analogous identity at the endpoints after exchanging the support minimum and maximum.

Thus the reflected pair $-Y,-X$ satisfies the same uniform entropic gap.

Apply the upper-tail argument to that pair. For all sufficiently large $m$, it gives the reflected counterpart of (B6).

Consider a lower threshold $z=ms$, where

$$
s<m_Y+\varepsilon.
$$

By (B1),

$$
-s\geq -m_X+\varepsilon,
$$

so the reflected upper-tail comparison applies at $-z$. It gives

$$
\Pr(-X^{(m)}\geq-z)
\leq
\Pr(-Y^{(m)}>-z).
$$

Equivalently,

$$
\Pr(X^{(m)}\leq z)
\leq
\Pr(Y^{(m)}<z).
\tag{B7}
$$

Taking complements yields

$$
\Pr(X^{(m)}>z)
\geq
\Pr(Y^{(m)}\geq z).
\tag{B8}
$$

In particular,

$$
\Pr(X^{(m)}\geq z)
\geq
\Pr(Y^{(m)}\geq z).
$$

The distinction between the open and closed tails in (B7)–(B8) handles atoms at the threshold.

Choose $m$ sufficiently large for both the original and reflected upper-tail estimates. These bounds now establish the required weak tail ordering at every real threshold.

### B.4. Strictness

The support maxima satisfy

$$
\max\operatorname{supp}X^{(m)}=mh_X
>
mh_Y=\max\operatorname{supp}Y^{(m)}.
$$

At the threshold $mh_X$,

$$
\Pr(X^{(m)}\geq mh_X)>0,
\qquad
\Pr(Y^{(m)}\geq mh_X)=0.
$$

The strict inequality follows because independent copies can simultaneously attain the support maximum of $X$ with positive probability.

This establishes strict first-order stochastic dominance for all sufficiently large repetition counts and proves Lemma 1. $\square$

## Appendix C. Additive evaluation and measure representation

### C.1. A maximal collection of comparisons

Call a collection $C$ of real functions on a nonempty parameter set $T$ **safe** if it contains zero, is closed under addition and contains no uniformly positive function.

Here a function $f$ is uniformly positive if there exists $e>0$ such that

$$
f(t)\geq e
\qquad\text{for all }t\in T.
$$

The collections constructed in §7.3 are safe.

Zorn's lemma extends $C$ to a maximal safe collection $C^\ast$. The required upper bound for a nonempty chain is its union. Additive closure is preserved because any two functions in the union belong together to some member of the chain.

The maximal collection has the completeness property

$$
f\in C^\ast
\quad\text{or}\quad
-f\in C^\ast
\tag{C1}
$$

for every real function $f$ on $T$.

To establish this, suppose both orientations were absent. The additive extension generated by adjoining $f$ consists of functions

$$
d+mf,
\qquad d\in C^\ast,\quad m\in\mathbb N.
$$

Maximality implies that this extension contains a uniformly positive function. Since $C^\ast$ is safe, the corresponding $m$ must be positive.

Adjoining $-f$ would similarly produce a uniformly positive function

$$
h-kf
$$

for some $h\in C^\ast$ and positive integer $k$.

Taking $k$ copies of the first expression and $m$ copies of the second eliminates $f$. The result

$$
kd+mh
$$

is uniformly positive and belongs to $C^\ast$, a contradiction.

No closure under real scalar multiplication has been used.

### C.2. Constructing the functional

For a bounded function $f$, define

$$
P(f)=
\sup\{c\in\mathbb R:\ c-f\in C^\ast\},
\tag{C2}
$$

where constants are identified with constant functions.

To see that this is well defined, suppose

$$
l\leq f(t)\leq u
$$

for every $t$.

The function $f-(l-1)$ is uniformly positive. Hence (C1) implies

$$
(l-1)-f\in C^\ast.
$$

Likewise, since $u+1-f$ is uniformly positive,

$$
f-(u+1)\in C^\ast.
$$

The defining set in (C2) is therefore nonempty.

Whenever

$$
a-f\in C^\ast,
\qquad
f-b\in C^\ast,
$$

their sum is the constant $a-b$. Safety gives

$$
a\leq b.
\tag{C3}
$$

In particular, $u+1$ is an upper bound on the defining set.

The completeness property and (C3) yield the useful implications

$$
a<P(f)\quad\Longrightarrow\quad a-f\in C^\ast,
\tag{C4}
$$

and

$$
P(f)<b\quad\Longrightarrow\quad f-b\in C^\ast.
\tag{C5}
$$

Indeed, if $f-a$ belonged to $C^\ast$, (C3) would imply $P(f)\leq a$. This proves (C4) by completeness. The proof of (C5) is analogous.

#### Normalization

Since zero belongs to $C^\ast$,

$$
c-c=0\in C^\ast.
$$

Equation (C3) then implies

$$
P(c)=c
$$

for every constant $c$.

#### Additivity

Suppose

$$
a<P(f),\qquad b<P(h).
$$

By (C4) and additive closure,

$$
(a-f)+(b-h)=(a+b)-(f+h)\in C^\ast.
$$

Consequently,

$$
a+b\leq P(f+h).
$$

Taking $a,b$ arbitrarily close to their respective suprema gives

$$
P(f)+P(h)\leq P(f+h).
$$

Similarly, if

$$
a>P(f),\qquad b>P(h),
$$

then (C5) gives

$$
(f+h)-(a+b)\in C^\ast.
$$

By (C3),

$$
P(f+h)\leq a+b.
$$

Taking arbitrarily close upper bounds proves

$$
P(f+h)=P(f)+P(h).
\tag{C6}
$$

#### Order preservation

Suppose $f\leq h$ pointwise and, contrary to the desired conclusion,

$$
P(f)>P(h).
$$

Choose constants satisfying

$$
P(h)<b<a<P(f).
$$

Equations (C4)–(C5) imply

$$
a-f\in C^\ast,\qquad h-b\in C^\ast.
$$

Adding gives

$$
(a-f)+(h-b)
=
a-b+h-f
\geq a-b>0
$$

uniformly, contradicting safety.

Therefore,

$$
f\leq h
\quad\Longrightarrow\quad
P(f)\leq P(h).
\tag{C7}
$$

#### Evaluation of the original comparisons

Every bounded $f\in C^\ast$ satisfies

$$
P(f)\leq0.
\tag{C8}
$$

Indeed, $f-0\in C^\ast$, so (C3) bounds every element of the defining set in (C2) by zero.

Since $C\subseteq C^\ast$, this proves Lemma 2. $\square$

### C.3. Real homogeneity

Additivity first gives integer homogeneity, including negative integers because

$$
P(-f)=-P(f).
$$

Let $f$ be bounded with $|f|\leq M$, and let $c\in\mathbb R$.

Order preservation and normalization imply

$$
|P(f)|\leq M.
$$

For a positive integer $m$, put

$$
k=\lfloor mc\rfloor.
$$

The inequalities

$$
0\leq mc-k<1
$$

give

$$
|mcf-kf|\leq M
$$

pointwise.

Order preservation, normalization and integer homogeneity imply

$$
|mP(cf)-kP(f)|\leq M.
$$

Since $|P(f)|\leq M$, we also have

$$
|mcP(f)-kP(f)|\leq M.
$$

Combining the two estimates yields

$$
m|P(cf)-cP(f)|\leq2M.
$$

Letting $m$ increase gives

$$
P(cf)=cP(f).
\tag{C9}
$$

Thus $P$ is a positive linear functional on bounded functions. Its restriction to continuous functions on any compact parameter space is also a positive linear functional.

### C.4. Continuity of entropic score functions

Return to $T=\overline{\mathbb R}$.

For each finite lottery $X$, the function

$$
t\longmapsto K_t(X)
$$

is continuous on this compact extended interval.

At finite nonzero parameters, continuity follows from continuity and positivity of the exponential moment

$$
M_X(t)=\mathbb E[e^{tX}].
$$

At zero, let $m_X(t)$ denote the mean under the exponential tilt at $t$.

Jensen's inequality gives

$$
t\mathbb E[X]\leq\log M_X(t).
$$

Applying the same inequality to the tilted lottery at parameter $-t$, and using

$$
\mathbb E_t[e^{-tX}]=\frac1{M_X(t)},
$$

gives

$$
\log M_X(t)\leq t m_X(t).
$$

Consequently,

$$
\min\{\mathbb E[X],m_X(t)\}
\leq K_t(X)\leq
\max\{\mathbb E[X],m_X(t)\}.
$$

The tilted mean is continuous and satisfies $m_X(0)=\mathbb E[X]$. The squeeze theorem establishes continuity at zero.

At positive infinity, write

$$
h=\max\operatorname{supp}X,
\qquad
q=\Pr(X=h)>0.
$$

For $t>0$,

$$
qe^{th}\leq M_X(t)\leq e^{th}.
$$

Hence

$$
h+\frac{\log q}{t}
\leq K_t(X)\leq h.
$$

It follows that

$$
K_t(X)\longrightarrow h
\qquad\text{as }t\to+\infty.
$$

Reflection gives convergence to the support minimum at negative infinity.

This proves continuity at every extended parameter.

### C.5. A direct probability-measure representation

The functional $P$ is defined on all bounded functions, including indicators. Define

$$
F(x)=P(\mathbf1_{[-\infty,x]}).
\tag{C10}
$$

By order preservation and normalization, $F$ is nondecreasing, takes values in $[0,1]$, and satisfies

$$
F(+\infty)=1.
$$

Define its generalized inverse by

$$
Q(r)=
\inf\{x\in\overline{\mathbb R}:r\leq F(x)\},
\qquad 0<r\leq1.
\tag{C11}
$$

The defining set is nonempty because $F(+\infty)=1$.

The function $Q$ is nondecreasing and thus Borel measurable. Let $\lambda$ be uniform probability on $(0,1]$, and define

$$
\mu=Q_\#\lambda.
$$

This is a Borel probability measure on $\overline{\mathbb R}$.

The function $F$ need not be right-continuous. The construction relies only on the weaker implication

$$
F(a)<r\leq F(b)
\quad\Longrightarrow\quad
a\leq Q(r)\leq b.
\tag{C12}
$$

Indeed, $r\leq F(b)$ gives $Q(r)\leq b$, while $F(a)<r$ excludes every point weakly below $a$ from the defining set in (C11), giving $a\leq Q(r)$.

We will show that for every continuous function $f$,

$$
P(f)=\int_{\overline{\mathbb R}}f(t)\,d\mu(t).
\tag{C13}
$$

#### The initial endpoint contribution

The lowest point of the extended interval must be handled separately.

If

$$
0<r\leq F(-\infty),
$$

then $Q(r)=-\infty$.

Real homogeneity therefore gives

$$
\boxed{
\begin{aligned}
P(f\mathbf1_{\{-\infty\}})
&=f(-\infty)F(-\infty)\\
&=\int_0^{F(-\infty)}f(Q(r))\,dr.
\end{aligned}}
\tag{C14}
$$

This identity includes the possibility of positive initial mass. No endpoint restriction has been imposed at this stage.

In particular, the identity concerns the initial quantile interval determined by $F(-\infty)$. It does not require identifying $F(-\infty)$ with the entire mass that the resulting measure assigns to $-\infty$.

#### Interval increments

For $a<b$ in $\overline{\mathbb R}$, write

$$
l=\min_{t\in[a,b]}f(t),
\qquad
u=\max_{t\in[a,b]}f(t).
$$

Since

$$
l\mathbf1_{(a,b]}
\leq f\mathbf1_{(a,b]}
\leq u\mathbf1_{(a,b]},
$$

positivity and linearity give

$$
\begin{aligned}
l\bigl(F(b)-F(a)\bigr)
&\leq P(f\mathbf1_{(a,b]})\\
&\leq u\bigl(F(b)-F(a)\bigr).
\end{aligned}
\tag{C15}
$$

By (C12), every quantile index $r\in(F(a),F(b)]$ satisfies $Q(r)\in[a,b]$. Hence

$$
\begin{aligned}
l\bigl(F(b)-F(a)\bigr)
&\leq \int_{F(a)}^{F(b)}f(Q(r))\,dr\\
&\leq u\bigl(F(b)-F(a)\bigr).
\end{aligned}
\tag{C16}
$$

The two quantities in (C15)–(C16) lie in the same interval. Their discrepancy is therefore bounded by

$$
\boxed{
\begin{aligned}
&\left|
P(f\mathbf1_{(a,b]})
-\int_{F(a)}^{F(b)}f(Q(r))\,dr
\right|\\
&\qquad\leq
\operatorname{osc}_{[a,b]}(f)
\bigl(F(b)-F(a)\bigr),
\end{aligned}}
\tag{C17}
$$

where

$$
\operatorname{osc}_{[a,b]}(f)=u-l.
$$

The integral in (C17) is over quantile indices in $(F(a),F(b)]$. Without right continuity of $F$, it cannot simply be identified with the integral of $f$ against $\mu$ over the parameter interval $(a,b]$. The use of the closed interval $[a,b]$ in the oscillation bound accommodates this distinction.

#### Summing the discrepancies

Fix $\varepsilon>0$.

The extended real interval is order-homeomorphic to a compact real interval. Continuity and compactness therefore give a finite partition

$$
-\infty=x_0<x_1<\cdots<x_k=+\infty
$$

such that

$$
\operatorname{osc}_{[x_{j-1},x_j]}(f)
\leq\varepsilon
$$

for every $j$.

Decompose $f$ into its initial endpoint contribution and the successive interval contributions,

$$
f=
f\mathbf1_{\{-\infty\}}
+
\sum_{j=1}^k
f\mathbf1_{(x_{j-1},x_j]}.
$$

Use (C14) for the initial endpoint and (C17) for the remaining intervals. Finite additivity of $P$ and ordinary additivity of the quantile integrals give

$$
\begin{aligned}
\left|
P(f)-\int_0^1 f(Q(r))\,dr
\right|
&\leq
\varepsilon\sum_{j=1}^k
\bigl(F(x_j)-F(x_{j-1})\bigr)\\
&=\varepsilon\bigl(1-F(-\infty)\bigr)\\
&\leq\varepsilon.
\end{aligned}
$$

Since $\varepsilon>0$ was arbitrary,

$$
P(f)=\int_0^1 f(Q(r))\,dr
=
\int_{\overline{\mathbb R}}f(t)\,d\mu(t).
$$

This establishes (C13).

The representation is required only on continuous functions. It makes no claim that the measure reproduces $P$ on every bounded function.

The supplied Lean proof obtains the same conclusion by propagating local oscillation bounds along the compact ordered interval, beginning with the separate identity at $-\infty$.

### C.6. Application to payoff lotteries

By §C.4, every entropic score function is continuous on $\overline{\mathbb R}$.

Consequently,

$$
\begin{aligned}
P(K_\cdot(X))
&=\int_{\overline{\mathbb R}}K_t(X)\,d\mu(t)\\
&=V_\mu(X)
\end{aligned}
$$

for every finite payoff lottery $X$.

The common functional constructed from observed comparisons therefore admits exactly the probability-measure representation required in Theorem 2.

## Appendix D. Correspondence with the supplied Lean development

The following tables identify the principal declarations underlying the mathematical arguments. Names are relative to the `FE073` namespace unless otherwise indicated.

Several distinctions are important when reading the tables.

- `Correspondence.expected_iff` and `Correspondence.lottery_iff` state the general equivalences under their respective domain hypotheses.
- The specialized declarations `expected_symmetric`, `expected_zeroSum`, `expected_intersection`, `lottery_symmetric`, `lottery_zeroSum` and `lottery_intersection` establish necessity on the named domains.
- The corresponding fields of `DomainConclusions` contain the equivalences assembled for those domains.
- `Correspondence.playerRestriction` uses the formal `Domain` structure, which includes both renaming closure and product closure. The relaxation discussed after Proposition 1 is supplementary.
- The designated-best-responder construction in §5.3 and Proposition 6 in §10.1 are supplementary mathematical arguments.

### D.1. Environment and expected-payoff characterization

| Mathematical content | Principal Lean declarations |
|---|---|
| Games, mixed strategies and independent profile probabilities | `Game`, `Mixed`, `Mixed.mass`, `Mixed.mass_total` |
| Pure deviations, expected payoffs and payoff laws | `Game.outcome`, `Mixed.law`, `Mixed.expected`, `Mixed.draw`, `Mixed.law_congr_opponents` |
| Domain structure and closure hypotheses | `Domain`, `Domain.permute`, `Domain.paired` |
| Restricted domains | `Game.Symmetric`, `Game.ZeroSum`, `symmetricDomain`, `zeroSumDomain`, `Domain.inter` |
| Nonempty correspondences and anonymity | `Correspondence`, `Correspondence.inhabited`, `Correspondence.Anonymous` |
| Monotonicity and bracketing | `Correspondence.PayoffMonotone`, `Correspondence.Brackets`, `Game.combine`, `Mixed.tensor` |
| Closure under renaming and products | `Game.Symmetric.fixed`, `Game.Symmetric.combine`, `Game.ZeroSum.rename`, `Game.ZeroSum.combine` |
| Product probability and payoff identities | `Mixed.mass_tensor`, `Mixed.law_tensor`, `Mixed.draw_tensor`, `Mixed.expected_tensor` |
| Observed comparisons and pooling across players | `Correspondence.SeenAt`, `Correspondence.Seen`, `Correspondence.localRules`, `Correspondence.move`, `Correspondence.pooledRules` |
| Abstract comparison rules | `ComparisonRules`, `ComparisonRules.appendCopies`, `ComparisonRules.positiveOfWitness` |
| Log-odds comparisons | `LogPair`, `ComparisonRules.reverseLog`, `ComparisonRules.sumLog`, `ComparisonRules.scaleNat`, `ComparisonRules.scaleInt`, `ComparisonRules.logNonneg` |
| Common slope and normalization | `ComparisonRules.logBound`, `ComparisonRules.dichotomy`, `normalizeLogit` |
| Nash support condition and mixed deviations | `Mixed.NashAt`, `Mixed.Nash`, `Mixed.noMixedGain` |
| Ordinary logit conditions | `Mixed.LogitAt`, `Mixed.Logit`, `Mixed.LogitAt.odds`, `Mixed.LogitAt.positive` |
| Principal restriction and necessity | `Correspondence.ExpectedRestriction`, `Correspondence.expectedRestriction` |
| Sufficiency and equivalence | `Correspondence.ExpectedRestriction.monotone`, `Correspondence.expected_iff` |
| Specialized restricted-domain necessity | `expected_symmetric`, `expected_zeroSum`, `expected_intersection` |
| Assembled expected-payoff equivalence | `DomainConclusions.expected` |
| Calibration game | `Game.bits`, `Game.bit_outcome`, `Mixed.bit_expected_gap`, `Mixed.draw_bits`, `Mixed.bit_precision_unique` |
| Player-specific conclusion | `Correspondence.playerRestriction`, `DomainConclusions.individual` |
| Heterogeneous precisions | `Game.exists_personal`, `Correspondence.personalFamily`, `Correspondence.conflicting_units`, `Correspondence.personal_failure` |

### D.2. Lottery characterization

| Mathematical content | Principal Lean declarations |
|---|---|
| Finite payoff laws and stochastic dominance | `Represents`, `Lottery`, `Lottery.Dominates`, `Mixed.StrictFOSD`, `Correspondence.LotteryMonotone` |
| Support extrema and exponential moments | `Lottery.high`, `Lottery.low`, `Lottery.mgf`, `Lottery.kReal`, `Lottery.score` |
| Certainty-equivalent interpretation | `Lottery.utility`, `Lottery.utility_strict`, `Lottery.utility_kReal` |
| Additivity and translation | `Lottery.score_conv`, `Lottery.score_shift`, `Lottery.value_conv`, `Lottery.value_shift` |
| Repetition and exponential tilting | `Lottery.copies`, `Lottery.tilt`, `Lottery.variance_copies`, `Lottery.tilt_copies`, `Lottery.uniform_tilt` |
| Tail bounds and reflection | `Lottery.exp_tail_bound`, `Lottery.tilted_tail_bound`, `Lottery.upper_order_central`, `Lottery.eventually_upper_order`, `Lottery.tail_reflect`, `Lottery.openTail_reflect` |
| Eventual stochastic dominance | `Lottery.UniformGap`, `Lottery.eventually_dominates` |
| Behavioral implication of repeated dominance | `Correspondence.RiskAt.copies`, `Correspondence.RiskAt.order_of_repetition`, `Correspondence.RiskAt.order_of_uniformGap` |
| Calibration and support alternatives | `Correspondence.risk_bit`, `Correspondence.RiskAt.no_gain_of_pure_bit`, `Correspondence.RiskAt.positive_of_bit` |
| Risk comparisons and lower bounds | `Correspondence.LogRisk`, `Correspondence.LogRisk.lower_bound` |
| Additive collections of comparisons | `Correspondence.support_safe`, `Correspondence.adjusted_safe` |
| Maximal extension and evaluation | `SafeScores.extend`, `SafeScores.maximal_total`, `SafeScores.cut`, `SafeScores.cut_add`, `SafeScores.cut_mono`, `SafeScores.price` |
| Common evaluation of observed log odds | `Correspondence.log_price`, `Correspondence.lottery_price` |
| Real homogeneity and continuity | `ScorePrice.on_mul`, `Lottery.continuous_score` |
| Quantile construction | `ScorePrice.lowerMass`, `ScorePrice.inverseMass`, `ScorePrice.price_increment`, `ScorePrice.integral_increment` |
| Initial endpoint and total discrepancy | `ScorePrice.discrepancy_bot`, `ScorePrice.discrepancy_bound` |
| Measure representation | `ScorePrice.measure_representation`, `Correspondence.lottery_measure` |
| Weak stochastic order and coupled payoff bounds | `Lottery.ev_le_of_tail`, `Lottery.score_le_of_tail`, `Lottery.value_mono`, `Mixed.draw_score_le`, `Mixed.draw_value_le` |
| Endpoint obstruction | `Lottery.value_atom_bound`, `Endpoint.Best.excludes`, `Endpoint.Best.presence`, `Endpoint.Best.impossible_top`, `Endpoint.Best.impossible_bot`, `Correspondence.support_noEndpoints` |
| Sufficiency under stochastic dominance | `Lottery.ev_lt_of_dominates`, `Lottery.kReal_lt_of_dominates`, `Lottery.value_le_of_dominates`, `Lottery.value_lt_of_dominates` |
| Lottery restriction and necessity | `Correspondence.LotteryRestriction`, `Correspondence.lottery_restriction` |
| Sufficiency and equivalence | `Correspondence.LotteryRestriction.monotone`, `Correspondence.lottery_iff` |
| Specialized restricted-domain necessity | `lottery_symmetric`, `lottery_zeroSum`, `lottery_intersection` |
| Assembled lottery equivalence | `DomainConclusions.lottery` |

### D.3. Feasibility and fixed points

| Mathematical content | Principal Lean declarations |
|---|---|
| Rankings and dominant sets | `Scarf.Ranking`, `Scarf.Ranking.Dominant`, `Scarf.Ranking.Minima`, `Scarf.Ranking.cover` |
| Eligible candidates and dominant extensions | `Scarf.Ranking.Eligible`, `Scarf.Ranking.eligible_le`, `Scarf.Ranking.extend_at` |
| Maximality and uniqueness of extensions | `Scarf.Ranking.extension_max`, `Scarf.Ranking.extension_unique`, `Scarf.Ranking.extension_coordinate`, `Scarf.Ranking.two_extensions` |
| Boundary hypotheses and exceptional incidence | `Scarf.Frame`, `Scarf.Frame.interior_extensions`, `Scarf.Frame.boundary_extension`, `Scarf.Frame.rim_incidence` |
| Parity and fully colored dominant cells | `Scarf.Incident.two_faces`, `Scarf.Frame.two_cells`, `Scarf.Frame.rainbow` |
| Finite and compact witnesses | `Scarf.finite_witness`, `Scarf.compact_witness` |
| Finite-simplex fixed point | `Scarf.simplex_fixed` |
| Mixed responses and marginalization | `Game.project`, `Game.marginal_mass`, `Game.fixed_mixed`, `Game.fixed_response` |
| Large-precision compactness | `Scarf.compact_inequalities`, `Mixed.Responds.gain_bound`, `Mixed.best_of_responses`, `Game.fixed_best` |
| Ordinary equilibria | `Game.exists_logit`, `Game.exists_nash` |
| Auxiliary endpoint evaluations | `Mixed.extendedScore`, `Mixed.extendedValue`, `Mixed.extendedScore_bounds` |
| Measurability and continuity of auxiliary evaluations | `Mixed.extendedScore_measurable`, `Mixed.continuous_extendedScore`, `Mixed.continuous_extendedValue` |
| Agreement with economic evaluations | `Mixed.extendedValue_of_full`, `Mixed.extendedValue_of_noEndpoints` |
| Risk-evaluated equilibria | `Game.exists_valueLogit`, `Game.exists_valueBest` |
| Feasibility of full equilibrium families | `Correspondence.supportFamily_closed`, `Correspondence.responseFamily_closed`, `FeasibleFamilies`, `feasibleFamilies` |
| Identical-strategy equilibria | `SymmetricPlay.same_draw`, `SymmetricPlay.logit`, `SymmetricPlay.best`, `IdenticalSelections`, `identicalSelections` |
| Restricting to identical strategies | `Correspondence.diagonalOnly`, `Correspondence.diagonalOnly_anonymous`, `Correspondence.diagonalOnly_brackets` |

### D.4. Examples and qualifications

| Mathematical content | Principal Lean declarations |
|---|---|
| Pairwise games and independent opponents | `Game.duel`, `Game.duel_symmetric`, `Game.duel_zeroSum`, `Duel.expected`, `Duel.mgf`, `Duel.shifted` |
| Four-action separation | `LotteryExample.moment_formula`, `LotteryExample.probability_root`, `LotteryExample.profile_logit`, `LotteryExample.profile_reversal`, `LotteryExample.family_valid`, `LotteryExample.separation` |
| Strict expected-payoff characterization | `Correspondence.strict_expected`, `Correspondence.strict_expected_iff` |
| Strict lottery characterization | `Lottery.HasFiniteMass`, `Correspondence.strict_bit_positive`, `StrictTest.dominance`, `StrictTest.same_extrema`, `Correspondence.strict_lottery_iff` |
| Identical-law ties | `Mixed.LawTies`, `Mixed.Undominated`, `Mixed.Undominated.binary_best`, `Mixed.Undominated.binary_uniform` |
| Replicated test games | `TieTest.modal`, `TieTest.player_modal`, `TieTest.error_bound`, `TieTest.impossible`, `TieTest.cyclic_bad`, `TieTest.matching_bad` |
| Domain-specific tie conclusions | `Correspondence.symmetric_tieObstruction`, `Correspondence.zeroSum_tieObstruction`, `Correspondence.expected_ties_iff`, `Correspondence.lottery_ties_iff`, `TieConclusions` |
| Repetition and its relation to bracketing | `Correspondence.CopyProduct`, `Correspondence.Repeats`, `Correspondence.Brackets.repeats` |
| Repetition counterexample | `CopyExample.copy_invariant`, `CopyExample.repeats`, `CopyExample.bit_precision`, `CopyExample.triple_precision`, `CopyExample.failure` |
| Transformed probabilities and statewise monotonicity | `Mixed.reweight`, `Mixed.SquaredLogit`, `Correspondence.StatewiseMonotone`, `Correspondence.squaredFamily_valid` |
| Six-action separation | `StatewiseExample.actual_row`, `StatewiseExample.expected_formula`, `StatewiseExample.response`, `StatewiseExample.actual_shift`, `StatewiseExample.separation` |
| Population-size dependence | `Correspondence.size_valid`, `Correspondence.different_sizes` |
| One-player boundary | `Mixed.single_law`, `Mixed.single_zeroSum`, `Correspondence.single_monotonicity`, `Correspondence.single_restriction`, `singlePlayerConclusions` |
| Combined domain conclusions | `DomainConclusions`, `domainConclusions` |
| Overall result | `resolution` in the root namespace |

## 13. Conclusion and evidentiary scope

The economic characterization survives restriction to symmetric games and to zero-sum games because both domains preserve the independent composition and player-renaming operations needed to compare behavior across environments.

Under anonymity, expected-payoff monotonicity and bracketing yield a domain-wide Nash-or-common-logit inclusion. The result also holds when every admissible game must be simultaneously symmetric and zero-sum.

The proof requires only actual selected profiles, finite independent products and elementary properties of real-number comparisons. In particular, the expected-payoff necessity argument does not require the construction of arbitrary asymmetric decision problems or games with aggregate surplus.

Removing anonymity leaves a player-specific classification. Heterogeneous positive precisions provide a counterexample to the common-parameter conclusion even under stronger monotonicity and tie requirements.

Weakening the payoff comparison to first-order stochastic dominance permits a common, additive evaluation of payoff risk. The resulting support-maximization branch requires an evaluation measure with no endpoint atoms. The logit branch permits endpoint masses, with positive finite-parameter mass required under strict lottery monotonicity.

The distinction between these interpretations is substantive. The four-action example establishes that an anonymous, bracketing correspondence satisfying strict lottery monotonicity can select a profile that violates ordinary expected-payoff monotonicity, even in a symmetric zero-sum game.

The six-action example further establishes that statewise payoff comparisons can coexist with violations of both the ordinary and risk-evaluated restrictions.

The supplied Lean theorem `resolution` assembles the principal classifications, counterexamples, feasibility results and population qualifications. For every fixed finite player set with at least two players, its conclusion consists of the following seven components.

1. `DomainConclusions` for the symmetric domain.
2. `DomainConclusions` for the zero-sum domain.
3. `DomainConclusions` for their intersection.
4. `TieConclusions` for the symmetric domain.
5. `TieConclusions` for the zero-sum domain.
6. `IdenticalSelections` for symmetric games.
7. `SinglePlayerConclusions` for the one-player boundary.

Its supporting declarations also address existence of the risk-evaluated equilibrium families through `Game.exists_valueBest` and `Game.exists_valueLogit`.

Three supplementary mathematical arguments have been distinguished from the literal statements attributed to the supplied Lean declarations.

- The player-specific result in §5.1 extends to domains requiring product closure alone.
- The designated-best-responder construction in §5.3 demonstrates that different players can occupy different branches.
- Proposition 6 in §10.1 establishes the expected-payoff restriction under expected-payoff monotonicity, anonymity, repetition and bracketing with a binary calibration game.

All examples and existence arguments presented here are analytical. No simulation is used as evidence for a theorem.

This exposition reconstructs the supplied mathematical argument and attributes the motivating question to Sandomirskiy, Sung, Tamuz and Wincelberg. The question is treated as a working formulation, and the conclusions are conditional on the precise conventions stated above. The exposition makes no priority claim.


**Prior work.** Sandomirskiy, Sung, Tamuz and Wincelberg established the unrestricted characterizations, the repeated-sum comparison and existence of the response families in [Theorems 1–2 and Appendices B–C](https://arxiv.org/pdf/2502.11243v3). The question here is whether necessity follows using only games in the specified class. [Aubrun and Nechita, Proposition 2.5](https://math.univ-lyon1.fr/~aubrun/recherche/article7.pdf#page=3) give an earlier stochastic comparison result. [Mu et al., Theorem 1](https://www.its.caltech.edu/~lpomatto/mas.pdf) give the representation of monotone additive statistics. [Brandl and Brandt](https://pub.dss.in.tum.de/brandt-research/maximin.pdf) characterize maximin strategies in zero-sum games under different axioms.

**Verification scope.** Harbor compiled the complete file offline. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. Human review is pending. No independent Comparator replay is claimed.
