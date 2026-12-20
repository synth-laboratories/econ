# FE220 · Simultaneous regret matching+
## A fixed potential game with arbitrarily large cumulative external regret under simultaneous regret matching+

### 1. Economic question and main result

Consider a finite normal-form game with $n\geq 3$ players, action sets $A_i$, and pure-strategy payoffs $u_i\in[0,1]$. The game admits an exact potential $\Phi$ if every unilateral change in a player's payoff equals the corresponding change in $\Phi$. Formally, for each player $i$, action pair $a_i,b_i$, and opponents' profile $a_{-i}$,

$$
u_i(b_i,a_{-i})-u_i(a_i,a_{-i})
=
\Phi(b_i,a_{-i})-\Phi(a_i,a_{-i}).
$$

Players repeatedly interact using independent mixed strategies and observe their full expected utility vectors. They simultaneously update their strategies through regret matching+, starting from arbitrary mixed strategies and zero regret vectors.

The simultaneous case appears in [Anagnostides, Tewolde, Zhang, Panageas, Conitzer and Sandholm, §5](https://arxiv.org/pdf/2510.17067v2#page=14). The result below takes the worst case over initial profiles for each horizon. It makes no claim about alternating play. The FE-220 follow-up concerns whether there is a bound uniform over games, initializations, and horizons, depending polynomially on the total number of actions $M=\sum_i|A_i|$. [Anagnostides et al., arXiv:2510.17067](https://arxiv.org/pdf/2510.17067v2#page=14)

The construction in the supplied Lean source establishes the following stronger negative result.

**Theorem.** There exists a fixed 14-player identical-interest game, with two actions per player and dyadic payoffs in $[0,1]$, together with a distinguished player $Z$, such that

$$
\forall B\in\mathbb R,\quad
\exists T\geq 5,\quad
\exists e\in(0,1),\quad
\operatorname{Reg}_Z(T)>B.
$$

Here $e$ parametrizes the initial mixed strategy of one other player, $S$. Every payoff, action set, and remaining initial strategy is fixed.

More quantitatively, for every $T\geq5$, there exists an admissible initialization for which, simultaneously at every integer $t\in[5,T]$,

$$
\frac{\sqrt t}{16384}
\leq \operatorname{Reg}_Z(t)
\leq \|r_Z^t\|_2.
$$

Player $Z$ also has a unilateral improvement of at least $7/65536$ at each of these rounds.

With $M=28$ fixed, this contradicts any proposed polynomial bound $CM^d$. Indeed, it rules out every finite bound depending exclusively on $M$.

The principal declarations are `FE220.fixed_horizon`, `FE220.unbounded`, and the concluding `resolution`.

### 2. The learning rule and the object being bounded

All players in the construction have actions $0$ and $1$. Let $p_i$ denote player $i$'s probability of action $1$ at a given pre-update profile. Write

$$
D_i=u_i(1,p_{-i})-u_i(0,p_{-i})
$$

for the expected payoff difference between the two actions.

The player's expected payoff under her current strategy is

$$
(1-p_i)u_i(0,p_{-i})+p_i u_i(1,p_{-i}).
$$

Consequently, the instantaneous regrets for actions $0$ and $1$ are

$$
-p_iD_i,\qquad (1-p_i)D_i.
$$

Maintain two clipped regret coordinates $r_0,r_1$ and two signed cumulative coordinates $c_0,c_1$. One update consists of

$$
\begin{aligned}
r_0'&=\max\{0,r_0-p_iD_i\},\\
r_1'&=\max\{0,r_1+(1-p_i)D_i\},\\
c_0'&=c_0-p_iD_i,\\
c_1'&=c_1+(1-p_i)D_i.
\end{aligned}
$$

The next action probability is

$$
p_i'=
\begin{cases}
\dfrac{r_1'}{r_0'+r_1'},&r_0'+r_1'>0,\\[6pt]
p_i,&r_0'+r_1'=0.
\end{cases}
$$

All four regret coordinates initially equal zero.

These formulas capture the previous-strategy fallback and simultaneous updating in the question. The state after $t$ completed updates determines the strategy played at round $t+1$.

The external regret after $T$ rounds is precisely

$$
\operatorname{Reg}_i(T)=\max\{c_0^T,c_1^T\}.
$$

Because $c_b^T\leq r_b^T$ coordinatewise, external regret is bounded above by the Euclidean norm of the clipped regret vector.

The formal definitions `State`, `start`, `step`, `normalize`, and `run` implement this process. The declarations `inc_eq`, `score_sum`, `score_actual`, and `regret_eq` establish its relationship to the economic definition of regret. Validity throughout the trajectory follows from `run_valid`, and the norm inequality follows from `regret_le_norm`.

Tracking the signed coordinates is indispensable. Their growth establishes the failure of the external-regret bound itself.

### 3. The fixed 14-player game

Partition the players into nine players $Y_1,\ldots,Y_9$, three players $W_1,W_2,W_3$, and two further players $S,Z$.

For a pure profile, let $k$ count the $Y$ players selecting action $1$, and let $\ell$ count the $W$ players selecting action $1$. Write $s,z\in\{0,1\}$ for the actions of $S,Z$.

Define two coefficient sequences $g_k,h_k$ through the following table.

| $k$ | $224g_k$ | $1792h_k$ |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | -40320 | 1792 |
| 2 | 92484 | -9520 |
| 3 | -143856 | -8829 |
| 4 | 178785 | 11332 |
| 5 | -178785 | 21818 |
| 6 | 143856 | 1080 |
| 7 | -92484 | -22652 |
| 8 | 40320 | 3584 |
| 9 | 0 | 0 |

Set $\theta=21/65536$. Every player's payoff equals the common potential

$$
\begin{aligned}
\Phi(k,\ell,s,z)=\frac12+\theta\bigg[
&zg_k-\mathbf 1_{\{\ell=3\}}\\
&+s(\ell-3)
+\mathbf 1_{\{\ell=2\}}\frac{h_k}{3}
\bigg].
\end{aligned}
$$

This fully specifies a finite game independently of any initialization or horizon.

The coefficient bounds $|g_k|\leq800$ and $|h_k|\leq13$ imply that the absolute value of the expression in brackets is at most $800+1+3+13/3$. Multiplication by $\theta$ places the resulting payoffs strictly within $[0,1]$. As every player receives $\Phi$, the exact-potential condition holds immediately.

Furthermore, the payoffs are integer multiples of $2^{-24}$.

These properties correspond to `gNum`, `hNum`, `raw`, `table`, `potential`, `payoff`, `coefficient_bounds`, `table_range`, `payoff_exact`, and `table_dyadic`.

### 4. Expected incentives and the mechanism of the construction

Initialize each group symmetrically. Permutation symmetry within the $Y$ and $W$ groups then preserves their common strategies and regret states. Denote the four probabilities by $y,w,s,z$.

Introduce the Bernstein polynomials

$$
G(y)=\sum_{k=0}^9\binom9k y^k(1-y)^{9-k}g_k,
$$

$$
H(y)=\sum_{k=0}^9\binom9k y^k(1-y)^{9-k}h_k.
$$

Their unilateral counterparts are

$$
dG(y)=\sum_{k=0}^8\binom8k y^k(1-y)^{8-k}(g_{k+1}-g_k),
$$

with $dH$ defined analogously. The use of eight independent draws reflects a $Y$ player's comparison between her two actions, holding fixed the strategies of her eight fellow $Y$ players.

Taking expectations of the potential under independent mixed strategies gives

$$
\mathbb E[\Phi]
=
\frac12+\theta\left[
zG(y)-w^3+3s(w-1)+w^2(1-w)H(y)
\right].
$$

The individual payoff differences, after dividing by $\theta$, are therefore

$$
\begin{aligned}
D_Y&=z\,dG(y)+w^2(1-w)dH(y),\\
D_W&=-w^2+s+\left(\frac{2w}{3}-w^2\right)H(y),\\
D_S&=3(w-1),\\
D_Z&=G(y).
\end{aligned}
$$

For instance, the incentive of a $W$ player follows by comparing action $1$ with action $0$ against the other two $W$ players. This produces the displayed coefficient $2w/3-w^2$.

Positive common scaling of payoff differences preserves mixed-strategy trajectories under regret matching+ and scales every regret coordinate proportionally. We may thus analyze these four unscaled differences and multiply the resulting regrets by $\theta$.

The declarations `count_forced`, `expectation_table`, `utility_table`, and `difference_Y` through `difference_Z` derive these incentive formulas from the pure payoff table. The declarations `step_scale`, `expand_step`, and `actual_path` establish exact correspondence between the reduced four-state dynamics and the original 14-player game.

The coefficient sequences have been chosen to satisfy

$$
\begin{array}{c|rrr}
y&G(y)&H(y)&dH(y)\\ \hline
0&0&0&1\\
1&0&0&-2\\
1/3&1&0&9/4\\
2/3&-1&3/8&-45/16
\end{array}
$$

and the identity

$$
dG(y)=
\big[(3y-1)(3y-2)\big]^3
\frac{-5040+105084y-105084y^2}{224}.
$$

These are finite polynomial identities, established by `endpoint_zero`, `endpoint_one`, `values_left`, `values_right`, and `dG_factor`.

The triple zeros of $dG$ at $1/3$ and $2/3$ have a central economic function. They suppress the feedback from $Z$'s changing strategy into the leading-order incentives of the $Y$ group. Near these two probabilities, the $W$ players generate small payoff differences that produce substantial movements in the $Y$ players' strategies because their accumulated clipped regrets are also small. In turn, these movements generate substantial alternating incentives for $Z$.

### 5. Initialization and entry into the alternating dynamics

Fix the initial action-1 probabilities

$$
(y,w,s,z)=(0,1,e,0),
\qquad 0<e<1.
$$

Every regret coordinate starts at zero. In what follows, regret coordinates refer to the unscaled reduced dynamics.

At round one, the $W$ players receive payoff difference $e-1$. Their clipped regrets become $(1-e,0)$, and they switch to action $0$. The other groups have zero payoff differences. In particular, the fallback rule preserves the initial mixture $s=e$.

During round two, $D_W=e$ and $D_S=-3$. The $W$ regrets become $(1-e,e)$, so their new probability is exactly $e$. Player $S$ switches to action $0$ and remains there thereafter, since $D_S=3(w-1)\leq0$ whenever $w$ is a valid probability.

During round three, the $Y$ players receive

$$
D_Y=e^2(1-e)>0.
$$

They switch to action $1$, with clipped regret coordinates $(0,e^2(1-e))$. Meanwhile, the $W$ group retains a probability of order $e$.

At round four, the $Y$ players receive the negative payoff difference

$$
-2w^2(1-w).
$$

Since $w/e\to1$ as $e\downarrow0$, their resulting clipped regret coordinates, divided by $e^2$, converge to $2$ and $1$. Their new probability therefore converges to $1/3$.

Player $Z$ has zero signed and clipped regrets throughout these four rounds, since the pre-update $Y$ probabilities are $0,0,0,1$, at which $G$ vanishes.

The startup is established by `round_one`, `round_two`, `round_three`, `round_four_z`, and `s_inactive`. The rescaled state after round four is certified by `phaseW_four`, `phaseY_four`, and `response_four`.

### 6. Rigorous construction of the limiting cycle

The limit $e\downarrow0$ is singular because some regret denominators vanish. The proof addresses this by tracking the precise orders of the relevant quantities.

The declaration `Expansion` formalizes a first-order expansion

$$
f(e)=a+eR(e),
\qquad R(e)\longrightarrow R_*,
$$

valid for all sufficiently small positive $e$. The expansion is preserved under addition, multiplication, polynomial evaluation, and division when the limiting denominator is strictly positive.

`LinearTerm` and `SquareTerm` apply this expansion to quantities after removing a factor of $e$ or $e^2$.

At each fixed stage of the limiting dynamics, write the $W$ state in the form

$$
w=e(A+O(e)),\qquad
r_{W,0}=1+O(e),\qquad
r_{W,1}=e(A+O(e)),
$$

where $A>0$. For $Y$, track

$$
y=x+O(e),\qquad
(r_{Y,0},r_{Y,1})
=e^2(u+O(e),v+O(e)).
$$

The formal invariants strengthen each displayed error term by requiring convergence of its first-order coefficient. They are implemented by `WPhase` and `YPhase`.

Because $s=0$, the leading $W$ payoff difference satisfies

$$
\lim_{e\downarrow0}\frac{D_W}{e}
=\frac{2A}{3}H(x).
$$

Consequently, the next $W$ scale is

$$
A'=A+\frac{2A}{3}H(x),
$$

provided $A'>0$. The left regret coordinate retains limit one.

For $x\in\{1/3,2/3\}$, the factorization of $dG$ and the first-order control of $y-x$ yield

$$
dG(y)=O(e^3).
$$

Thus, given convergence of $Z$'s probability,

$$
\lim_{e\downarrow0}\frac{D_Y}{e^2}
=A^2dH(x).
$$

After removing the common $e^2$ factor, the next $Y$ regret coordinates have limits

$$
u'=u-xA^2dH(x),\qquad
v'=v+(1-x)A^2dH(x).
$$

When both are strictly positive, the resulting probability converges to $v'/(u'+v')$. The positivity also ensures that the same clipping branches apply to genuine trajectories for sufficiently small positive $e$.

These transition arguments are precisely the content of `dy_rescaled`, `dw_rescaled`, `w_drive`, `y_drive`, `move_w`, `move_y`, `advanceW`, and `advanceY`.

We can now compute the cycle.

At the beginning of a positive-incentive phase, suppose

$$
x=\frac13,\qquad
(u,v)=(2A^2,A^2).
$$

Using $dH(1/3)=9/4$,

$$
(u',v')=
\left(\frac54A^2,\frac52A^2\right).
$$

The new $Y$ probability is $2/3$. Since $H(1/3)=0$, the $W$ scale remains $A$.

During the next phase, $dH(2/3)=-45/16$, giving

$$
(u'',v'')
=
\left(\frac{25}{8}A^2,\frac{25}{16}A^2\right).
$$

Meanwhile,

$$
A'=A+\frac{2A}{3}\frac38=\frac54A.
$$

The new $Y$ regret coordinates are exactly

$$
(2(A')^2,(A')^2),
$$

restoring the original phase with $Y$ probability $1/3$.

All these rescaled regret masses are strictly positive. The induction can therefore continue through arbitrarily many fixed finite stages. The $Y$ probability alternates in the limit between $1/3$ and $2/3$, while $A$ grows geometrically by $5/4$ per pair.

The declarations `plus_next` and `minus_next` establish the transitions, and `plus_phase` and `minus_phase` establish the cycle's entire finite-stage induction.

### 7. Why player $Z$'s signed regret grows

The alternating $Y$ probabilities imply that the limiting unscaled payoff differences facing $Z$ are

$$
+1,-1,+1,-1,\ldots,
$$

beginning at round five.

Starting from probability zero and zero regrets, the first positive difference moves $Z$ to probability one and yields regret coordinates $(0,1)$. The next difference, $-1$, gives both clipped and signed coordinates the common value one, with strategy probability $1/2$.

Suppose the beginning of a subsequent pair has

$$
p_Z=\frac12,\qquad r_0=r_1=c_0=c_1=q,
\qquad q\geq1.
$$

After the positive difference, both sets of coordinates become

$$
\left(q-\frac12,q+\frac12\right),
$$

and the new probability is

$$
p_Z'=\frac12+\frac{1}{4q}.
$$

The subsequent negative difference restores equal coordinates, each now equal to

$$
q'=q+\frac{1}{4q}.
$$

The economic mechanism is the lagged response of regret matching+. Following a favorable payoff difference, $Z$ increases the probability of action $1$ just before the payoff ranking reverses. Over a full pair, both fixed actions acquire additional signed cumulative regret.

**Example.** The limiting unscaled $Z$ trajectory begins as follows.

| Completed rounds | Probability of action $1$ | Signed regrets $(c_0,c_1)$ |
|---:|---:|---:|
| 4 | $0$ | $(0,0)$ |
| 5 | $1$ | $(0,1)$ |
| 6 | $1/2$ | $(1,1)$ |
| 7 | $3/4$ | $(1/2,3/2)$ |
| 8 | $1/2$ | $(5/4,5/4)$ |

Every coordinate in these subsequent pairs stays positive. The calculation therefore applies directly to signed cumulative regret.

The recurrence, formalized by `balanced_plus` and `tilted_minus`, gives

$$
(q')^2=q^2+\frac12+\frac{1}{16q^2}
\geq q^2+\frac12.
$$

With $q_0=1$, `pairValue_lower` consequently establishes

$$
q_j^2\geq1+\frac j2.
$$

At completed rounds $6+2j$ and $7+2j$, the limiting signed regret for action $1$ is at least $q_j$. Since

$$
16q_j^2\geq16+8j>7+2j,
$$

this signed coordinate exceeds $\sqrt t/4$ at the corresponding round $t$. The same strict inequality holds at round five, when the coordinate equals one.

The declarations `odd_margin` and `even_margin` establish the required inequalities across both phases.

### 8. Transfer to actual finite-horizon play

The limiting calculation must be realized by genuine positive initializations of the fixed game.

`ResponseLimit` tracks convergence of all five coordinates of $Z$'s state, including both signed sums. The declaration `response_step` propagates this convergence through a regret update whenever the next limiting clipped mass is positive. Its justification combines continuity of arithmetic and clipping with `normalize_limit`, which handles normalization through the positive limiting denominator.

The initialization at completed round four and the subsequent strictly positive masses establish this condition at every later stage.

Consequently, for each fixed $t\geq5$, the signed regret of action $1$ in genuine reduced trajectories converges to the corresponding limiting value, which strictly exceeds $\sqrt t/4$.

Restoring the factor $\theta$ and using

$$
\frac{\theta}{4}=\frac{21}{262144}
>\frac1{16384},
$$

we obtain, for every fixed $t\geq5$ and all sufficiently small positive $e$,

$$
\operatorname{signedSum}_Z(t,1)
\geq\frac{\sqrt t}{16384}.
$$

Furthermore, the limiting best unilateral improvement for $Z$, in unscaled payoffs, is strictly greater than $1/3$ at every such round. This follows directly from its pre-update probabilities and the alternating differences. The actual improvement is thus eventually at least

$$
\frac{\theta}{3}=\frac7{65536}.
$$

These transfers are established by `eventual_signed`, `eventual_gain`, and `eventual_round`.

Now fix an arbitrary finite horizon $T\geq5$. The finitely many requirements for rounds $5,\ldots,T$ each hold in a sufficiently small right neighborhood of zero. Their intersection contains another such neighborhood. One positive $e<1$ therefore satisfies all the requirements simultaneously.

This finite intersection is `eventual_prefix`. Selecting the initialization and combining the signed-regret and norm inequalities yields `fixed_horizon`.

Finally, choose $T$ sufficiently large that $\sqrt T/16384>B$, and invoke `fixed_horizon`. This proves `unbounded` and refutes any proposed bound depending exclusively on $M$.

### 9. Payoff scaling and the optional binary-payoff extension

For a payoff range $[L,L+\Delta]$, replace every payoff by $L+\Delta u_i$. When $\Delta>0$, the constant $L$ cancels from every instantaneous regret, and positive scaling preserves both branches of regret normalization. Therefore

$$
\operatorname{Reg}^{L,\Delta}_i(T)
=\Delta\operatorname{Reg}_i(T).
$$

The clipped norm scales by the same factor. When $\Delta=0$, every payoff is constant and regret is zero. These conclusions follow from `range_actual`, `range_signed`, and `range_regret`.

The optional 39-player extension strengthens the counterexample to pure payoffs in $\{0,1\}$.

Each original pure payoff equals $m/2^{24}$ for an integer $0\leq m\leq2^{24}$. Add 25 binary-action players, initially mixing independently and fairly. From their actions, form 24 binary digits by taking the exclusive-or of each adjacent pair. Treat the digits as a binary integer $J$, and give every player the deterministic common payoff $\mathbf 1_{\{J<m\}}$.

Conditional on any one added player's action being fixed, the remaining 24 fair bits induce a uniform distribution over the $2^{24}$ possible digit vectors. Indeed, fixing one action and specifying every adjacent difference uniquely determines the entire vector of actions. The conditional expected payoff is therefore $m/2^{24}$, regardless of that player's selected action.

The original players retain their original expected utility vectors. Each added player is indifferent between her two actions, and her zero regrets preserve her fair mixture through the fallback rule. Induction gives exact equality of the original players' trajectories in both games.

The source implements this deterministic payoff construction recursively in `lottery`. Its conditional expectations are established by `lottery_mean` and `event39_mean`. The incentive identities and trajectory correspondence follow from `utility39_old`, `utility39_new`, and `actual39_eq`.

The extension has 39 players and $M=78$. `binary_prefix` additionally shows that the initialization can be chosen from the dyadic sequence $e=2^{-d}$, since this sequence approaches zero through positive values.

### 10. Scope, attribution, and verification status

The central result is the fixed 14-player dyadic-payoff construction supplied in the FE-220 proof. The 39-player binary-payoff construction is a further extension of that result.

The horizon quantifier precedes the initialization quantifier. For every finite horizon, a sufficiently small positive $e$ supports the entire required prefix. The permissible initialization may depend strongly on the horizon. This is compatible with a fixed-instance guarantee whose constant depends on initialization.

The existence of one fixed initialization with indefinitely unbounded regret remains outside the established theorem. Quantitative bounds on the initialization precision needed to sustain a given horizon also remain open within this proof.

The offline Lean 4.36.0 replay checked both constructions. The axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. Human technical review and independent Comparator verification remain pending.
