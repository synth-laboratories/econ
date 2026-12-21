# Can we find an exact Nash equilibrium quickly at square-root density?

**Yes.** Two players have $n$ actions each. Every action pair gives each player a zero or a one. All payoff bits are independent, and each equals one with probability $p$. The players see the whole game. We want an exact equilibrium, with no profitable deviation, even in unlikely games.

Assume $p\sqrt n$ stays between two fixed positive constants. A deterministic program finds an equilibrium in expected time proportional to $n^2$ under the stated bit operations. The original formal theorem has a logarithmic factor. A separate formal check establishes the sharper bound for this machine.

## Why a quick scan is insufficient

If any cell pays both players one, that cell is an equilibrium. The probability of missing all such cells is $(1-p^2)^{n^2}$. It falls exponentially, but the fallback algorithm can be exponentially expensive. A small success probability per cell can leave the two exponents in the wrong order.

## Two actions can be enough

Search next for two rows and two columns whose four outcomes alternate between wins for the two players. If both randomize equally, either action in the selected pair earns one half. Check that every outside row misses both kinds of wins at some selected column, and likewise for outside columns. Then no outside action can improve the payoff.

These tests overlap. The extra restriction makes a qualifying pair of rows determine its pair of columns, and conversely. This limits how many certificates a single changed cell can destroy. A concentration argument drives the probability of reaching exhaustive search below $\exp(-c n\log n)$ for some $c>0$.

## The cost of being exact

If both quick searches fail, the program enumerates candidate systems and checks rational solutions. A parity argument guarantees success even at ties. The stronger tail bound pays for this last step in expectation.

The program starts with two stacks of $n^2$ bits. Its output rules require emptying at least one stack, one bit at a time. That explains the matching lower bound for this implementation. The result leaves the much sparser regime near $p=1/n$ unresolved.

Andrea Collevecchio, Gábor Lugosi, Adrian Vetta and Rui-Ray Zhang, [*Finding a Nash equilibrium of a random win-lose game in expected polynomial time*, p. 4](https://arxiv.org/pdf/2510.12846#page=4).

The source isolates the remaining density ranges. The present proof covers the square-root range. The separately checked quadratic refinement concerns the finite program and the input and output conventions used here.

[Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review and limits](review/decision.md)

FE214 · v1 · Lean checked · Human review pending
