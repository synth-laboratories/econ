# How far apart can two Bayesian forecasts get?

Two forecasters start with the same chance $p$ of a binary event. A designer chooses their private signals and may correlate them, even after conditioning on the event. Each forecast is the event probability given that forecaster's signal. The designer wants to maximize the expected absolute gap raised to a power $\alpha>2$. Large disagreements then count disproportionately.

**Keep the base rate fixed.** Take any $0<p<1$ other than one half. The answer is an exact series whose partial sums come from finite calculations. It also describes an experiment attaining the value. The series may be expensive to evaluate.

**The obstacle is calibration.** Suppose people saying 30 percent are right 30 percent of the time. Changing all those reports to 25 percent leaves their actual success rate unchanged. Simply rounding forecasts can turn a feasible experiment into an impossible one.

Instead, let an old forecast $x$ fall between adjacent grid points. Choose weights on the two points with average $x$. For each point $v$, split its weight into a fraction $v$ from event cases and the rest from nonevent cases. This consumes exactly the old group’s supply of both states. The designer draws the two new reports independently conditional on the state and both old forecasts. Each draw uses just that forecaster’s old forecast and the state. Even after pooling groups, every new report is calibrated.

**How much did we lose?** On a grid with spacing $1/n$, each forecast moves by at most one step. The gap changes by at most two steps, and raising it to the chosen power magnifies errors by at most $\alpha$. Every calibrated grid experiment is available to the original designer. Conversely, the split turns any original experiment into a feasible grid competitor. Its payoff cannot exceed the grid maximum $L_n$. So the movement estimate bounds the difference between $L_n$ and the unrestricted maximum $V$.

$$0\leq V-L_n\leq 2\alpha/n.$$

On the grid the unknowns are probabilities of triples consisting of the state and both reports. Calibration and the prior impose linear equations. Enumerating independent supports gives a finite recipe for the maximum. Double the grid resolution repeatedly. The first grid, with only zero and one, forces agreement. The successive improvements therefore sum to $V$.

A subsequence of optimal grid laws converges weakly. The prior, calibration tested against continuous functions and the payoff survive this limit. Privately reveal each coordinate to its forecaster. This proves attainment without assuming a finite optimal alphabet or a unique limit.

[Proof](manuscript.md) · [Prior work](review/prior.md) · Human review pending
