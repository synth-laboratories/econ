# FE-190 · VCG outcomes from sequential first-price auctions
### A counterexample under simultaneous iterated weak dominance

**Setting and problem.** Consider a complete-information market with finitely many bidders and indivisible goods. Each bidder $i$ has unit demand, a positive value $v_i$, and a set of acceptable goods $A_i$. Her valuation for a bundle $S$ is

$$
V_i(S)=v_i\mathbf 1\{S\cap A_i\neq\varnothing\}.
$$

The seller chooses an order and auctions the goods sequentially. At each stage, bidders submit nonnegative real bids simultaneously. A highest bidder receives the good and pays her bid, with ties resolved by a fixed lottery. Previous bids and winners are publicly observable.

The implementation problem asks whether some sale order always admits a subgame-perfect equilibrium that survives iterated elimination of weakly dominated pure contingent plans and reproduces an efficient Vickrey–Clarke–Groves (VCG) allocation with its exact externality payments.

**Result.** The universal assertion is false when equal bidder valuations are permitted. A market with two bidders and one good defeats every admissible tie-breaking rule. The impossibility persists even without the equilibrium requirement and under arbitrary joint randomization over surviving plans.

**The counterexample.** Let both bidders value the unique good at one. There is only one possible sale order, and awarding the good to either bidder maximizes welfare.

For an efficient allocation $a^*$, write $W(a^*)$ for total welfare and $W_{-i}^*$ for maximum welfare attainable without bidder $i$. The VCG pivot payment is

$$
p_i^{\mathrm{VCG}}
=W_{-i}^*-\bigl[W(a^*)-V_i(a_i^*)\bigr].
$$

Whichever bidder $w$ wins, the other bidder could generate the same welfare in her absence. Consequently,

$$
p_w^{\mathrm{VCG}}=1-(1-1)=1.
$$

The winner must surrender her entire valuation. This is the crux of the counterexample because bidding one's entire valuation is weakly dominated.

**Dominance and deletion.** Let $\pi_i(x,y)$ denote bidder $i$'s probability of winning with bid $x$ against bid $y$. Her expected utility is

$$
U_i(x,y)=\pi_i(x,y)(1-x).
$$

For every bid $b\geq1$ and every opposing bid $y$,

$$
U_i(b,y)\leq0\leq U_i(1/2,y).
$$

Against an opposing bid of zero, the inequality is strict:

$$
U_i(1/2,0)=1/2>1-b=U_i(b,0).
$$

Thus bidding one-half weakly dominates every bid of at least one, independently of tie-breaking.

Simultaneous deletion compares strategies against the same pre-deletion menus, so zero remains available as a witness during the first round. Because the auction ends after its opening bids, replacing any complete plan opening at $b\geq1$ with the constant one-half plan establishes the same dominance relation over complete strategies.

Every surviving plan therefore opens strictly below one. First-price payments yield the contradiction

$$
\boxed{
\text{Survival}\implies p_w<1,
\qquad
\text{VCG replication}\implies p_w=1.
}
$$

The contradiction holds for every possible winner. Under joint randomization, both plans survive simultaneously almost surely, so randomization cannot restore exact implementation.

**Scope and significance.** Without the refinement, both bidders bidding one constitutes a subgame-perfect equilibrium implementing VCG. Moreover, every interior real bid $x\in(0,1)$ survives iterated deletion. A lower alternative loses against some intermediate opposing bid, while a higher alternative earns less against an opposing bid below $x$. These interior witnesses remain available inductively throughout deletion.

The obstruction therefore concerns exact payments despite nonempty surviving strategy sets. It extends to any bid domain containing zero and some bid strictly between zero and one. Distinct valuations, coarser bid domains and approximate equilibrium implementation remain separate questions.

The result refutes the supplied FE-190 formulation. Its applicability to Conjecture 1 of Feldman, Lucier and Syrgkanis (2013) depends on the original conjecture's conventions concerning valuation ties, bidding and degeneracies.