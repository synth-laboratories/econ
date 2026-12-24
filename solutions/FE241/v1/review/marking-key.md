# FE241 · Marking key (12 points total)

Each question is graded on a 0–2 scale strictly against `one-pager.md`.

## Reconstruct the argument (10 points)

### Q1 — Model, excluded assumptions, and headline result (2 points)
- **2/2:** Identifies four agents with private starting points $s_i \in \mathbb{R}$ of unit intervals, public start $y \in \mathbb{R}$ chosen without transfers, capped cost $\min\{1, |s_i - y|\}$, social cost $\mathrm{SC}(y,s) = \sum_{i=1}^4 \min\{1, |s_i - y|\}$, and $\mathrm{OPT}(s) = \min_{y \in \mathbb{R}} \mathrm{SC}(y,s)$. Notes USP rules are report-independent lotteries over deterministic strategyproof rules with guarantees on all profiles including zero-optimum unanimous profiles $(x,x,x,x)$, explicitly without assuming anonymity, onto-reports, or rank-based selection. States $C^* = 5/4$ attained by $\mu^* = \frac{1}{2}\delta_{f_2} + \frac{1}{2}\delta_{f_3}$ (with $C_{\mathrm{det}}^* = 3/2$).
- **1/2:** Covers the model and the $5/4$ answer for $\mu^*$, but omits one major element (e.g., capped cost, zero-optimum coverage, or excluded structural assumptions).
- **0/2:** Misstates the cost, mechanism class, or optimal ratio.

### Q2 — Strategyproofness and upper bounds (2 points)
- **2/2:** Notes piecewise concavity gives $\mathrm{OPT}(s) = \min\{C_2, C_3\}$ and explains that with three reports fixed as $z_1 \le z_2 \le z_3$, $f_2$ projects the fourth report onto $[z_1, z_2]$ and $f_3$ onto $[z_2, z_3]$, which is strategyproof because $m(t) = \min\{1, t\}$ is nondecreasing. Uses the nonnegative decomposition $3C_2 - 2C_3 \ge 0$ (from monotonicity and subadditivity of $m$) and symmetry $3C_3 \ge 2C_2$ to obtain $C_2, C_3 \le \frac{3}{2}\mathrm{OPT}(s)$ (deterministic $3/2$) and $(C_2 + C_3)/2 \le \frac{5}{4}\mathrm{OPT}(s)$ (USP $5/4$), noting equality on $(0,0,1,2)$, $(0,1,2,2)$, and zero-optimum profiles.
- **1/2:** Gives the projection argument or the $3C_2 \ge 2C_3$ derivation correctly, but misses the other half, symmetry, or zero-optimum/tightness check.
- **0/2:** Incorrect strategyproofness argument or wrong ratio derivation.

### Q3 — First-principles local rigidity chain (2 points)
- **2/2:** States that capped costs admit non-Moulin unanimous strategyproof rules, motivating a direct argument from strategyproofness. Correctly chains the three lemmas on $[u,v]^4$ with $v - u < 1$ and unanimity at $u, v$: (i) Universal Push traps the output in $[\min\{y, s_i+1\}, y]$ when moving $s_i$ toward $y = f(s)$ to $x'$ with $y - x' < 1$ (and symmetrically downward); (ii) iterating pushes excludes $(u-1, u) \cup (v, v+1)$ and traps $f(s) \in [u, v]$; (iii) because all distances on $[u, v]$ are strictly below $1$, costs are uncapped, so strategyproofness forces coordinatewise monotonicity.
- **1/2:** Names the three lemmas and the reason for avoiding Moulin, but omits a key hypothesis (such as $<1$ diameter or unanimity at $u, v$) or leaves the logical link incomplete.
- **0/2:** Invokes Moulin/phantom structure or misstates the lemmas.

### Q4 — Non-anonymous extension and two-case sum bound (2 points)
- **2/2:** Notes the leftward extension uses a pair-swapping reflection rather than anonymity, preserving fixed agent indices while propagating values across a $\delta$-step grid in a diameter-$<1$ interval. Walks both cases cleanly for $p_1 = f(h,h,a,a)$ and $p_2 = f(a,a,3h,3h)$: if $p_1 \ge a - 2\delta$, leftward extension gives $f(0,0,a,a) = p_1$ and agent $4$'s uncapped deviation ($2a - p_1 \le a + 2\delta < 1$) forces $f(s^*) \ge a - 2\delta$; if $p_1 < a - 2\delta$, conflicting extensions at $(h,h,3h,3h)$ force $p_2 < a + 2\delta$, rightward extension gives $f(a,a,2a,2a) = p_2$, and agent $1$'s deviation forces $f(s^{**}) \le a + 2\delta$. Concludes the triggered profile costs at least $3a$ and the other at least $\mathrm{OPT} = 1 + a$, summing to at least $1 + 4a$.
- **1/2:** Explains either the pair-swapping reflection or the two-case argument correctly, but drops the $(h,h,3h,3h)$ collision, the uncapping inequality $a + 2\delta < 1$, or the $1 + 4a$ sum.
- **0/2:** Fails to capture the case split or assumes anonymity.

### Q5 — Finite intersection and limiting bound (2 points)
- **2/2:** Explains that the deterministic bound only needs unanimity on the finite grid $Q_m = \{j\delta : 0 \le j \le 4m\}$ of size $4m + 1$. Zero-optimum guarantees force almost-sure unanimity on each $q \in Q_m$, so intersecting only those $4m + 1$ measurable events preserves probability $1$. Taking expectations over $\mathrm{SC}(f(s^*),s^*) + \mathrm{SC}(f(s^{**}),s^{**}) \ge 1 + 4a$ with $\mathrm{OPT}(s^*) = \mathrm{OPT}(s^{**}) = 1 + a$ yields $C \ge \frac{1 + 4a}{2(1 + a)} = \frac{5m - 4}{4m - 2}$ (using $a = \frac{m - 1}{m}$), which tends to $5/4$ as $m \to \infty$.
- **1/2:** Identifies the finite intersection of $4m + 1$ zero-optimum events or computes the limit $\frac{5m - 4}{4m - 2} \to \frac{5}{4}$, but omits the expectation step or mixes up $\mathrm{OPT} = 1 + a$.
- **0/2:** Claims an uncountable intersection or gives the wrong bound.

## Required counterfactual (2 points)

### Q6 — Setting $a = 1$ in the lower-bound construction (2 points)
- **2/2:** Covers all three parts accurately:
  1. *What survives:* The upper bound $C^* \le 5/4$ via $\mu^*$ (and $C_{\mathrm{det}}^* \le 3/2$), $\mathrm{OPT}(s) = \min\{C_2, C_3\}$, and strategyproofness of $f_2, f_3$ all survive globally—indeed $\mu^*$ remains tight on $(0,0,1,2)$ and $(0,1,2,2)$ ($\mathrm{OPT} = 2$, $C_2, C_3 \in \{2,3\}$, average $5/2$). Zero-optimum unanimity on any finite grid inside $[0, 2]$ still holds, and the local rigidity lemmas still apply on *strictly smaller* sub-boxes of diameter $< 1$ (e.g., $[1/2, 1]$ and $[1, 3/2]$).
  2. *What loses its guarantee:* Every lemma applied across the length-$1$ half-blocks $[0, 1]$, $[1/2, 3/2]$, and $[1, 2]$—Diameter-$<1$ Pareto Efficiency, Local Monotonicity, and Finite-Grid Diagonal Extension—loses its strict hypothesis $v - u < 1$ (or $v_M - u < 1$). The uncapped deviation bounds at $s^*$ and $s^{**}$ also fail because $a + 2\delta = 1 + 2\delta > 1$ (indeed $2a - p_1 = 2 - p_1 \ge 1$ hits the cost cap $1$ for any $p_1 \le 1$, yielding a vacuous bound).
  3. *What can be concluded about $C^*$:* The $a = 1$ attempt alone cannot certify $C^* \ge 5/4$, despite $\mu^*$ being tight there; equally, it does *not* show $C^* < 5/4$, because choosing $a = (m - 1)/m < 1$ restores every strict $< 1$ inequality and yields $\frac{5m - 4}{4m - 2} \to \frac{5}{4}$.
- **1/2:** Correctly notes that the $< 1$ diameter/uncapping conditions fail at $a = 1$ and that this does not refute $C^* = 5/4$, but misses one of the three parts (e.g., what survives globally/on sub-boxes, or the distinction between the failed lower-bound step and tightness of $\mu^*$).
- **0/2:** Claims $a = 1$ still certifies $C^* \ge 5/4$, or concludes from the broken argument that $C^* < 5/4$.
