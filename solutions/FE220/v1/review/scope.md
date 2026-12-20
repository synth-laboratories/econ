**Automated statement review**

The offline Lean 4.36.0 replay checked both constructions. The axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. Human technical review and independent Comparator verification remain pending. The reviewer below saw the source before the verification receipt was attached.

---

**ACCEPT.** The 14-player construction refutes the uniform polynomial bound for actual signed cumulative external regret. It faithfully covers the FE-220 follow-up, including its initialization and horizon quantifiers.

## 1. Quantifiers and theorem direction

The decisive result is `FE220.unbounded`, which establishes

$$
\forall B\in\mathbb R,\ \exists T\ge 5,\ \exists e\in(0,1):
\quad \operatorname{Reg}_Z(T)>B.
$$

The game, payoffs, action sets and player $Z$ are fixed throughout.

The concluding `resolution` establishes the stronger quantitative bound

$$
\forall T\ge5,\ \exists e\in(0,1),\ \forall t\in[5,T]:
\quad
\operatorname{Reg}_Z(t)\ge\frac{\sqrt t}{16384}.
$$

Since $M=28$ is fixed, choosing $B=C28^d$ defeats every proposed polynomial. Indeed, `resolution` explicitly refutes bounds given by any function $F(M)$.

The initialization may depend on the horizon, exactly as the question permits. The quantifier order is compatible with the parent’s fixed-instance bound when its constant depends on initialization.

## 2. Fidelity to the economic model

The construction satisfies every essential modeling requirement.

| Requirement | Declaration and assessment |
|---|---|
| At least three players | `player_count` establishes 14. |
| Finite nonempty action sets | Every player has two Boolean actions. `action_count` establishes $M=28$. |
| Normalized payoffs | `payoff_range` establishes membership in $[0,1]$ for every player and pure profile. |
| Exact potential | `payoff_exact` establishes an identical-interest game, an admissible subclass of exact potential games. |
| Independent mixed strategies | `draws`, `independent` and `utility` implement independent Bernoulli expectations with the selected player's action forced. |
| Simultaneous updates | `run` computes every player's utility difference from the same pre-update profile. |
| Zero regret initialization | `start` initializes both clipped and signed coordinates to zero. |
| Previous-strategy fallback | `normalize` retains the previous probability when the clipped mass vanishes. |
| Valid mixed strategies | `initial_valid` and `run_valid` establish probabilities in $[0,1]$ throughout. |
| Signed external regret | `score_sum`, `score_actual` and `regret_eq` identify the accumulated signed utilities and their maximum over both actions. |

In particular, `inc_eq` establishes that the two-action update using payoff difference $d$,

$$
(-pd,\ (1-p)d),
$$

equals the instantaneous regret vector in Algorithm 2.

The time indexing is correct. State zero represents the initial strategy, and state $T$ represents $T$ completed updates.

## 3. Reconstruction of the key argument

The game contains nine $Y$ players, three $W$ players, and players $S,Z$.

**Initialization.** The initial probability of action `true` is respectively $0,1,e,0$ across these groups. `round_one`, `round_two`, `round_three` and `round_four_z` establish the startup dynamics. The small initial probability $e$ creates regret masses of order $e$ for the $W$ players and order $e^2$ for the $Y$ players. All regrets of $Z$ remain zero through round four.

**Alternating incentives.** The declarations `difference_Y`, `difference_W`, `difference_S` and `difference_Z` derive the group incentives from the actual payoff table.

The essential polynomial identities are

$$
\begin{aligned}
G(1/3)&=1,& G(2/3)&=-1,\\
H(1/3)&=0,& H(2/3)&=3/8,\\
dH(1/3)&=9/4,& dH(2/3)&=-45/16.
\end{aligned}
$$

I independently checked these identities, the factorization in `dG_factor`, and the pure payoff range using exact integer arithmetic.

The triple zeros in `dG_factor` suppress $Z$'s feedback into the leading-order $Y$ dynamics. The rescaled limiting cycle proved by `plus_next` and `minus_next` alternates between $Y$-probabilities $1/3$ and $2/3$. The $W$ scale increases by a factor $5/4$ every second round.

**Signed regret growth.** Player $Z$ consequently receives alternating limiting utility differences $+1,-1$ in the rescaled dynamics. After the first pair, both regret coordinates and both signed cumulative coordinates equal one. Each subsequent pair transforms their common value according to

$$
q\longmapsto q+\frac{1}{4q}.
$$

`balanced_plus`, `tilted_minus` and `pairValue_lower` establish the recurrence and

$$
q_j^2\ge 1+\frac j2.
$$

Crucially, these declarations track the signed coordinates `c0` and `c1` throughout.

**Transfer to genuine trajectories.** The main perturbation argument uses `Expansion`, `advanceW`, `advanceY`, `ResponseLimit` and `response_step`. Positive rescaled masses justify the normalization operations. `actual_path` proves exact correspondence between the reduced dynamics and the original game.

`eventual_prefix` combines finitely many eventual inequalities, and `fixed_horizon` selects one admissible initialization satisfying all of them through the requested horizon. This is a legitimate finite-horizon argument, even though the permissible initialization may become extremely small.

## 4. Stronger norm claim and payoff scaling

The lower bound is witnessed by the fixed action `true` of player $Z$. `regret_le_norm` proves

$$
\operatorname{signedSum}_Z(T,\mathrm{true})
\le \operatorname{Reg}_Z(T)
\le \|r_Z^T\|_2.
$$

Thus both proposed uniform bounds fail.

`eventual_gain` and `fixed_horizon` additionally establish a unilateral improvement of at least $7/65536$ at every round from five through the selected horizon.

The payoff scaling is handled by `range_actual` and `range_regret`. For payoff range $[L,L+B]$, the construction gives

$$
\operatorname{Reg}^{L,B}_i(T)=B\operatorname{Reg}_i(T).
$$

Every positive range therefore inherits unbounded regret across the initialization family. Zero range gives zero regret.

## 5. Optional 39-player extension

The 14-player dyadic-payoff game already settles the follow-up.

The additional construction strengthens the payoff restriction to pure payoffs in $\{0,1\}$. It adds 25 ordinary binary-action players.

- `lottery_mean` and `event39_mean` certify the conditional expectations of the deterministic payoff table.
- `utility39_old` preserves the original players' utility vectors.
- `utility39_new` establishes indifference for each added player.
- `actual39_eq` proves that their zero regrets preserve their initial fair mixtures through the fallback rule.
- `binary_prefix` transfers the regret lower bound and permits dyadic initialization.

The added players operate under the same simultaneous learning rule. Their independent mixed actions supply the averaging required by the construction.

## 6. Integrity and scope limitations

- The supplied source contains no apparent `sorry`, `admit`, custom axioms or substituted dynamics.
- The one-sided limiting argument uses genuine positive initializations. Its conclusions are realized at finite horizons.
- The proof leaves the existence of a single initialization with indefinitely unbounded regret outside its scope.
- Independent kernel and axiom verification remains unverified. The supplied file ends with `#print axioms resolution`, but its output is absent and a Lean execution tool is unavailable here.

**Referee conclusion:** On the stated compilation premise, `resolution` fully answers the supplied uniform-bound question in the negative. Its fixed 14-player counterexample suffices, and its 39-player extension satisfies the additional binary-payoff restriction.