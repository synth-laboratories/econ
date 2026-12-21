# Does extragradient converge in every ratio game?

Imagine two players who repeatedly face the same strategic choice. The pair of actions determines today’s transfer and the probability that play ends. With stationary strategies the expected total transfer equals the expected transfer per round divided by the stopping probability. Both players can influence how long the game lasts.

### What should a learning rule deliver?

Each player takes a tentative step in the direction that improves their own payoff. They look at the incentives at that tentative pair and use them to take a real step **from the original pair**. Both steps project back to valid probabilities. This is extragradient. The question is whether, once we know the game, we can set one positive step size so the strategies themselves approach equilibrium from every start.

**No.** However close the required minimum stopping probability is to one, provided it is strictly below one, there is a rational game with four actions on each side and a unique equilibrium. Every positive constant step has a starting point whose entire trajectory stays a positive distance away.

### Why shrinking the step fails

The game puts two kinds of motion in the same four actions. A strong incentive makes sufficiently large steps bounce between two pure profiles. Small steps evade that trap. They face another one near the equilibrium, where the two weaker components of play rotate at frequencies in a one-to-three ratio.

Here the stopping probability varies with the minimizing player’s choice. It links the rotations in a way that can offset extragradient’s usual damping. After changing coordinates, the proof tracks two measures of amplitude and one of relative phase. Small displacements leave a narrow region through just two opposite faces. A path of starting points runs from one exit to the other. If every path member eventually escaped, two disjoint open sets would split a connected interval. So at least one never escapes.

The game is chosen first. The bad starting point and its distance guarantee can depend on the step. We learn nothing here about the fraction of bad starts. If stopping is certain, the denominator is constant and this channel disappears. Averaging iterates or adjusting the step during play changes the question.

[Daskalakis, Foster and Golowich, NeurIPS 2020, §5.1, Open Problem 1](https://papers.nips.cc/paper_files/paper/2020/file/3b2acfe2e38102074656ed938abf4ac3-Paper.pdf#page=8) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review](review/decision.md)

FE271 · Lean checked · Human review pending
