# Does a small discount guarantee a unique stationary equilibrium?

**No. Two stationary distributions persist at arbitrarily small discounts.**

Agents in an evolutionary game can move toward actions that offer higher value. A stationary solution has to balance two requirements. Action values include the benefit of future improvement. The resulting values must also justify the distribution of actions in the population.

A small discount makes agents more patient. Could enough patience force a unique stationary outcome for any fixed game? The phrase “fixed game” matters. Changing the utility function whenever the discount changes would leave that question unanswered.

### One game with two branches

The action interval is $[0,1]$. Every type initially puts half its mass at each endpoint. Let $s$ denote the mass that type zero puts at action one, clipped to $[0,1/2]$. Write $g(s)=4s(1-2s)$. At every discount agents have the same utility

$$
U(x)=2-g(s)x-(1-2s)^2x^2.
$$

The statistic uses the mass of a single point. This is continuous in the required total variation norm. The example relies on the fact that initial distributions may contain atoms.

If the population stays evenly split, all values are two. No move is an improvement and the stationary reweighting preserves the initial distribution. This is a solution for every positive discount.

For a second solution choose any $0<q<1/2$. Put mass $q$ on one for every type and the rest on zero. Try the value function $2-g(q)x$ at discount $\delta=8(1-q)q^2$.

### Why the two equations agree

The denominator in the population equation is $\delta+(x-q)g(q)$. At the endpoints it equals $4q^2$ and $4q(1-q)$. It stays positive between them. Multiplying the initial half-masses by the corresponding ratios of discount to denominator gives $1-q$ and $q$, exactly as proposed.

From any action $x$, only the mass at zero can improve on its value. The continuation benefit is

$$
\frac{(1-q)g(q)^2x^2}{2\delta}=(1-2q)^2x^2.
$$

That cancels the quadratic penalty in utility even at actions nobody occupies. Both equations now hold. Taking $q$ close to zero gives arbitrarily small discounts with two distinct distributions for the same primitives. This refutes eventual uniqueness without using nonexistence.

[Hidekazu Yoshioka, Motoh Tsujimura and Tomohiro Tanaka, §5](https://arxiv.org/pdf/2506.02644#page=29) · [Equations (24) and (25)](https://arxiv.org/pdf/2506.02644#page=11) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review](review/decision.md)

FE262 · Lean checked · Human review pending
