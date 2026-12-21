# Does entropy select an empirical Nash equilibrium?

**The answer changes with the derivative bound.** In a finite population, fix everyone’s final position. Guess the population statistic, trace each person backward using that same guess, and recompute the statistic at the recovered starting positions. The guess is a Nash response in this model if the calculation returns the original number.

A second procedure evolves the statistic by a conservation law. Before paths cross, following a path backward explains why the procedures agree. Once paths meet, an entropy rule determines which discontinuities are allowed. Does the resulting value still pass the fixed-point test?

## A restriction that changes the question

The statistic must vanish whenever the mean squared distance from the origin exceeds a given cutoff. This restriction applies to all probability laws.

First suppose the derivative with respect to the population is bounded uniformly at every location. Add a tiny amount of mass at a distant point. A mass of $1/a^2$ at distance $aA$ can push the second moment above the cutoff. The derivative bound limits the resulting change in the statistic to order $1/a$. Letting $a$ grow forces the original statistic to be zero too. Selection then holds in every dimension.

A uniform bound on the **mean square** of the derivative instead allows a large derivative at rare, distant locations. Now the statistic can vary.

## Where agreement survives

With one particle moving on a line, the ordering of positions still constrains which disagreements can form at shocks. The proof uses inequalities for averages on neighboring intervals. It works even when the value at a shock itself is arbitrary.

With two or more position coordinates in total, a temporary change in velocity makes two regions overlap early and separate later. If entropy agreed with the unique frozen responses throughout both late regions, the earlier overlap would have to carry two different values.

For each entropy solution in the example, disagreement persists on a set of positive volume at every time in some interval. The interval can depend on the solution. The conclusion concerns the stated empirical model, which treats velocity as given.

P. Jameson Graber, [2025 preprint, Remark 3.5](https://arxiv.org/pdf/2506.11868#page=20) and [journal version](https://doi.org/10.3934/mcrf.2025062).

**Earlier selection failures by P. Jameson Graber and Alpár R. Mészáros.** See [§4.4.3](https://arxiv.org/pdf/2208.10360#page=22) for smooth data with a nonconvex flux. The classification here concerns the stipulated increasing velocities and the cutoff on all laws.

[Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review and limits](review/decision.md)

FE260 · v1 · Lean checked · Human review pending
