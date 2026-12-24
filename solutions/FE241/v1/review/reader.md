# Comprehension check

**12/12 on the assessed page, including 2/2 on the required counterfactual.** This is an automated blind grading check. Human review remains pending.

An independent blind grader received only the [one-pager](../one-pager.md), all six [questions](../exercise.md), the frozen [marking key](marking-key.md), the [response](reader-response.md), and the house-style template. Grading was performed strictly against `marking-key.md` and `one-pager.md`, with no other files read. This automated check tests whether the response reconstructs the explanation against the key; it does not measure human comprehension.

## Assessment record

- Independent blind grade · 12/12 · Counterfactual 2/2 · **PASS**

## Recorded reasoning for each mark

1. **2/2** Correctly identifies the four agents with private unit-interval starts $s_i \in \mathbb{R}$, public start $y \in \mathbb{R}$ without transfers, capped cost $\min\{1, |s_i - y|\}$, $\mathrm{SC}(y,s)$, and $\mathrm{OPT}(s)$. Defines deterministic strategyproofness and USP report-independent lotteries with guarantees on all profiles including zero-optimum unanimous profiles $(x,x,x,x)$, explicitly excludes anonymity, onto-reports, and rank-based assumptions, and states $C^* = 5/4$ attained by $\mu^* = \frac{1}{2}\delta_{f_2} + \frac{1}{2}\delta_{f_3}$ alongside $C_{\mathrm{det}}^* = 3/2$.

2. **2/2** Notes piecewise concavity yields $\mathrm{OPT}(s) = \min\{C_2, C_3\}$ and explains projection of the fourth report onto $[z_1, z_2]$ (for $f_2$) and $[z_2, z_3]$ (for $f_3$), with strategyproofness following from monotonicity of $m(t) = \min\{1, t\}$. Reproduces the nonnegative decomposition $3C_2 - 2C_3 \ge 0$ (via subadditivity, nonnegativity, and monotonicity of $m$) and symmetry $3C_3 \ge 2C_2$, derives $C_2, C_3 \le \frac{3}{2}\mathrm{OPT}(s)$ and $(C_2 + C_3)/2 \le \frac{5}{4}\mathrm{OPT}(s)$, and notes tightness on $(0,0,1,2)$, $(0,1,2,2)$, and zero-optimum profiles (multiplicatively, avoiding division by zero).

3. **2/2** Correctly explains that capped costs admit non-Moulin unanimous strategyproof rules, requiring direct first-principles lemmas. Chains all three lemmas accurately on $[u,v]^4$ with $v - u < 1$ and unanimity at $u, v$: Universal Push trapping the output in $[\min\{y, s_i + 1\}, y]$ (and symmetrically downward), Diameter-$<1$ Pareto Efficiency excluding $(u-1, u) \cup (v, v+1)$ and then outputs $\le u-1$ or $\ge v+1$ to trap $f(s) \in [u,v]$, and Local Monotonicity from $|s_i - f(s)| \le v - u < 1$ leaving costs uncapped.

4. **2/2** Explains that leftward extension applies the rightward lemma to the pair-swapping reflection of $f$, avoiding anonymity. Walks both cases cleanly for $p_1 = f(h,h,a,a)$ and $p_2 = f(a,a,3h,3h)$: $p_1 \ge a - 2\delta$ locks $f(0,0,a,a) = p_1 \le a$ and agent $4$'s uncapped deviation ($2a - p_1 \le a + 2\delta < 1$) forces $f(s^*) \ge a - 2\delta$ with cost $\ge 3a$ (checked on $[a-2\delta, a]$, $(a,1]$, and $(1,\infty)$); $p_1 < a - 2\delta$ forces a collision at $(h,h,3h,3h)$ giving $p_2 < a + 2\delta \le 3h - 2\delta$, locking $f(a,a,2a,2a) = p_2 \ge a$ and agent $1$'s uncapped deviation forces $f(s^{**}) \le a + 2\delta$ with cost $\ge 3a$ by reflection symmetry. Adds $\mathrm{OPT} = 1 + a$ on the other profile to obtain $\ge 1 + 4a$.

5. **2/2** Explains that zero-optimum guarantees yield almost-sure unanimity on each point and that intersecting a continuum would involve uncountably many events, whereas the lemmas only require the $4m + 1$ points of $Q_m = \{j\delta : 0 \le j \le 4m\}$, whose finite intersection is measurable with probability $1$. Takes expectations using $\mathrm{OPT}(s^*) = \mathrm{OPT}(s^{**}) = 1 + a$ to derive $C \ge \frac{1 + 4a}{2(1 + a)} = \frac{5m - 4}{4m - 2} \to \frac{5}{4}$.

6. **2/2** Covers all three counterfactual parts accurately without mathematical errors. Identifies what survives globally (the four general lemmas, $\mathrm{OPT}(s^*) = \mathrm{OPT}(s^{**}) = 2$ with $C_2, C_3 \in \{2,3\}$, finite-grid almost-sure unanimity and intersection, and separately in part 3 the upper bound $C^* \le 5/4$ from $\mu^*$) and on strictly smaller sub-boxes of diameter $< 1$ (including $[1/2, 1]^4$, $[1, 3/2]^4$, and shortened boxes yielding $p_1 \in [1/2,1]$, $p_2 \in [1,3/2]$, and shortened diagonal extensions). Correctly identifies every failed guarantee on the length-$1$ half-blocks $[0,1]$, $[1/2,3/2]$, and $[1,2]$ (Diameter-$<1$ Pareto Efficiency, Local Monotonicity, all four Finite-Grid Diagonal Extensions including the $(1/2,1/2,3/2,3/2)$ collision), the failed uncapping condition $a + 2\delta = 1 + 2\delta > 1$ (making the deviation bounds vacuous at cap $1$ for $p_1 \le 1$ and $p_2 \in [1, 1+2\delta)$), and even the $3 - 2\delta < 3$ boundary-cost shift on $s^*$. Concludes correctly that $a = 1$ alone cannot certify $C^* \ge 5/4$, does not prove $C^* < 5/4$ (yielding no upper bound either; $C^* \le 5/4$ comes separately from $\mu^*$), and requires retreating to $a = (m-1)/m < 1$ and letting $m \to \infty$ to recover the lower bound.

The page, exercise, and marking key are mutually consistent. Minor note on Q6: while Q2 fully covers the upper bound and its tightness at $(0,0,1,2)$ and $(0,1,2,2)$ and Q6 notes $C_2, C_3 \in \{2,3\}$ and that $C^* \le 5/4$ comes separately from $\mu^*$, Q6 itself does not explicitly re-list that $C_{\mathrm{det}}^* \le 3/2$, $\mathrm{OPT}(s) = \min\{C_2, C_3\}$, strategyproofness of $f_2, f_3$, and the average-$5/2$ tightness of $\mu^*$ survive globally (reflecting that Q6 asks about replacing $a$ in the lower-bound construction). Q6 could make explicit that "parts of the argument" includes the upper-bound half.

## Version

- One-pager · `0eae0421f62cf1941e8c936458490f6da2c60b0d495505f9ee1066aa9e36a74e`
- Assessment · `5782a022598314f33b60a2fe6e22c04bc84254e31b3aac3aa502d3fb74144bfa`
- Marking key · `7cbd562138316e491b26dd20bad6a834a73835c1ac5165233931a0bbf6856153`
- Response · `dd138fe30004e46bd73dc1e379fd8451bee1972f95c4dd03458e0d06fc023bb9`
