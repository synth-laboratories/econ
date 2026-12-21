# Do selfish edge swaps guarantee polylogarithmic diameter?

**No.** An arbitrarily large network can be stable under individual edge swaps and still have diameter at least $\exp(c\sqrt{\log n})$ for a fixed $c>0$. This eventually exceeds every fixed power of $\log n$.

## What one person can change

Everyone cares about the sum of their distances to everyone else. One person may drop a connection and replace it with a link to any new neighbor. A tie is enough to keep the existing network stable. There is no price per edge.

Why would someone on the edge of a vast network pass up a shortcut to the other side? A shortcut helps only to the extent that its new endpoint is closer to many people. The old link may be indispensable for reaching many more.

## Count gains and losses separately

From every starting point, almost everyone is either $D-1$ or $D$ steps away. Suppose Alice replaces her link to Ben with one to Cara. Anyone in that narrow distance band for both Alice and Cara is already at most $D$ steps from Alice. Going through Cara takes at least $D$. Only people outside one of those bands could generate savings.

Now count destinations exactly $D$ steps from Alice for which every shortest route starts with Ben. If Cara is at least $D$ steps from such a destination, Alice loses at least one step there. The proof guarantees enough such losses to offset even the largest possible savings, for every choice of Alice, Ben and Cara.

## How the diameter grows

The counting argument first sets aside regions where the route guarantee fails. Inside each surviving region it discards only the individual destinations Cara can reach too quickly.

The construction joins smaller networks at carefully chosen junctions. Each level doubles a distance that the network actually realizes. After $\ell$ levels, $\log n$ grows at most quadratically in $\ell$. Together these estimates give the lower bound above.

Noga Alon, Erik Demaine, Mohammad Taghi Hajiaghayi and Tom Leighton, [*Basic Network Creation Games*, p. 3](https://www.tau.ac.il/~nogaa/PDFS/adhl4.pdf#page=3).

**Earlier solution to unboundedness by Morteza Alimi, Davide Bilò, Hans Gawendowicz and Pascal Lenzner.** [Theorem 1.4](https://arxiv.org/pdf/2612.27395#page=4) gives strict swap equilibria of unbounded diameter. Their rate is compatible with a polylogarithmic upper bound. The result here excludes every such bound for ordinary swap stability.

[Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review and limits](review/decision.md)

FE207 · v1 · Lean checked · Human review pending
