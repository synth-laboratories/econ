# Initial Inventory and Minimax Pricing Regret
### A counterexample in the adaptive two-period model

**Result.** Minimax absolute revenue regret can strictly decrease as initial inventory increases. In a fixed two-period market with two allowable prices and nondegenerate demand intervals, the exact minimax value is

$$
\boxed{V(s)=21-s\qquad\text{for }16\leq s\leq17.}
$$

Consequently, increasing inventory from sixteen to seventeen reduces optimal worst-case regret from five to four.

## Setting and problem

A seller prices a single product over two periods, beginning with inventory $s$, without replenishment or salvage value. Demand is uncertain, and no probability distribution is available. The seller chooses an opening price $a$, observes first-period sales $z$, and selects its second price through an arbitrary deterministic rule $f(z)$.

A demand realization $w=(d_1,d_2)$ specifies potential demand at every price in both periods. Demand is nonincreasing in price, and nature may select a fresh admissible vector each period.

For a price sequence $(i,j)$, revenue is

$$
R_{ij}=iz_i+j\min\{s-z_i,d_2(j)\},
\qquad z_i=\min\{s,d_1(i)\}.
$$

The hindsight benchmark knows both demand vectors and receives the same initial inventory. The seller minimizes its worst-case revenue shortfall,

$$
V(s)=\inf_{a,f}\sup_w
\left[\max_{i,j}R_{ij}-R_{a,f(z_a)}\right].
$$

The natural conjecture is that greater inventory weakly increases the absolute cost of imperfect information.

## Counterexample and proof strategy

Consider identical demand bounds in both periods.

| Price | Minimum demand | Maximum demand |
|---:|---:|---:|
| 1 | 13 | 15 |
| 2 | 2 | 7 |

Write $d_1=(l,x)$ and $d_2=(m,y)$, with coordinates ordered by increasing price. Throughout $16\leq s\leq17$, first-period demand can always be filled, cumulative low-price demand exceeds inventory, and cumulative high-price demand falls below inventory. Hence

$$
\begin{aligned}
R_{11}&=s,\\
R_{12}&=\min\{2s-l,l+2y\},\\
R_{21}&=\min\{s+x,2x+m\},\\
R_{22}&=2x+2y.
\end{aligned}
$$

The crux is establishing optimality across every adaptive continuation. For each opening price, a feasible policy supplies an upper bound, while adversarial realizations establish a matching lower bound.

## Exact derivation

**Opening high.** Consider charging $2$ followed by $1$. Since $R_{21}\geq17$, the low-low benchmark cannot outperform this policy, and

$$
R_{12}-R_{21}\leq2s-30\leq21-s.
$$

The remaining benchmark satisfies

$$
\begin{aligned}
R_{22}-R_{21}
&=\max\{x+2y-s,2y-m\}\\
&\leq\max\{21-s,1\}=21-s.
\end{aligned}
$$

For the matching lower bound, nature chooses $d_1=(13,7)$. Every continuation rule must respond to seven observed sales.

- If $f(7)=1$, choose $d_2=(13,7)$. The seller earns $s+7$, while charging high twice earns $28$, producing regret of at least $21-s$.
- If $f(7)=2$, choose $d_2=(13,2)$. The seller earns $18$, while charging high then low earns $s+7$, producing regret of at least $s-11\geq21-s$.

Thus $V_2(s)=21-s$.

**Opening low.** Charging $1$ followed by $2$ guarantees $R_{12}\geq17$. Consequently, $R_{11}-R_{12}\leq0$, $R_{21}-R_{12}\leq7$, and

$$
R_{22}-R_{12}
\leq\max\{43-2s,1\}=43-2s.
$$

Conversely, when $d_1=d_2=(15,7)$, any low-opening policy earns at most $15+2(s-15)=2s-15$, while hindsight earns $28$. Hence $V_1(s)=43-2s$.

Combining both opening values gives

$$
\boxed{V(s)=\min\{43-2s,21-s\}=21-s.}
$$

## Economic mechanism and scope

Under $d_1=d_2=(13,7)$, hindsight exhausts high-price demand and earns $28$ at either inventory. The optimal high-low policy sells the additional unit at price $1$, increasing revenue from $23$ to $24$. The informational disadvantage therefore shrinks by exactly one.

The counterexample holds for divisible and integer quantities under deterministic sales-contingent pricing. It relies on separately admissible demand vectors across periods. Persistent demand, randomized policies, and alternative regret criteria remain unresolved by this argument.