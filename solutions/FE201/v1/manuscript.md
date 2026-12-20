# FE-201 · Strong budget balance at fixed prices in multidimensional trade

*Human review pending*

## 1. The economic question and the result

Consider a market with one buyer and several sellers, each endowed with a distinct indivisible good. The buyer has additive values over feasible bundles, but technological or consumption constraints may prevent her from purchasing every good that generates positive gains from trade.

The first-best allocation maximizes aggregate gains from trade using complete information about values and costs. A fixed-price mechanism has considerably less information. It announces prices before types are realized, learns which sellers accept, and leaves the buyer to choose among the available bundles.

The central question is whether such a mechanism can approximate first-best gains from trade while satisfying **ex-post strong budget balance**. In particular, can the price paid by the buyer for each traded item equal the amount received by its seller while preserving the approximation rates of Result I of Cai, Goldner, Ma and Zhao (2021)?

The supplied argument gives an affirmative mathematical answer within the distributional and feasibility model specified below. It establishes two complementary guarantees. The general result preserves the entire feasibility family. The result for selectable families permits a deterministic restriction of the buyer's menu and removes the explicit dependence of the approximation factor on the number of items.

Write $n$ for the number of items and $r>0$ for the smallest probability that an individual item generates nonnegative gains from trade. Define

$$
K=\left\lceil\max\left\{1,\log_2\frac{2}{r}\right\}\right\rceil,
\qquad
m=\left\lceil\max\{1,\log_2(2n)\}\right\rceil.
$$

The exact approximation factors obtained from the supplied declarations are

| Feasibility environment | Approximation factor | Permitted menu |
|---|---:|---|
| Arbitrary nonempty downward-closed family | $(2K+3)(4m+5)$ | Full original family |
| $(\delta,\eta)$-selectable family | $8K/(\delta\eta)$ | Deterministic downward-closed submenu |

In both cases, a deterministic mechanism with nonnegative common prices is selected before the buyer's tie rule is specified. Its welfare guarantee holds simultaneously for every utility-maximizing buyer choice.

For fixed $r,\delta,\eta$, the selectable approximation factor is independent of $n$. If the minimum trade probability decreases as the economy grows, the factor can increase through its dependence on $r$.

The selectable factor can also exceed the general factor when $\delta\eta$ is small. For example, at $n=1$ and $r=1/2$, the general factor is $63$, whereas the selectable factor with $\delta\eta=0.1$ is $160$.

The proof has two principal economic ideas. First, marginal quantiles permit fixed prices to recover a substantial portion of efficient surplus despite the dependence of the efficient allocation on all private information. Second, that recoverable surplus must be translated into purchases that a utility-maximizing buyer will actually make. The two feasibility environments admit different solutions to this second problem.

The exposition reconstructs the mathematical argument from the supplied Lean text. Section 8 records the offline check.

## 2. Economic primitives and implementation

### 2.1 Types, feasibility and the benchmark

Let $I$ be a finite nonempty set of items, with $|I|=n$. Seller $i$ has opportunity cost $s_i$, and the buyer values item $i$ at $b_i$.

All $2n$ coordinates are mutually independent, almost surely nonnegative, real-valued random variables with continuous marginal cumulative distribution functions.

The distributions may differ across agents and items. Neither bounded support nor finite expected values are assumed.

The feasible bundles form a nonempty family

$$
\mathcal F\subseteq 2^I
$$

that is downward closed. Thus $S\in\mathcal F$ and $T\subseteq S$ imply $T\in\mathcal F$. In particular, the empty bundle is feasible.

For any vector $c$, define the surplus

$$
U(b,c;S)=\sum_{i\in S}(b_i-c_i).
$$

When $c=s$, this expression measures social gains from trade. When $c$ is a price vector, it measures buyer utility.

Fix a measurable selection $S^*(b,s)$ from the bundles maximizing $U(b,s;S)$ over $\mathcal F$. The finite feasibility family permits such a selection, as discussed in Section 6.4.

Define the realized and expected first-best gains by

$$
\operatorname{FB}(b,s)=U(b,s;S^*(b,s)),
\qquad
W^*=\mathbb E[\operatorname{FB}].
$$

Downward closure implies that every item in an efficient bundle has nonnegative gain. Otherwise, deleting it would improve the allocation.

Consequently, with

$$
X_i=(b_i-s_i)\mathbf 1_{\{i\in S^*\}},
$$

we have

$$
\operatorname{FB}=\sum_iX_i,
\qquad
W^*=\sum_i\mathbb E[X_i].
$$

Throughout the argument, expectations of nonnegative random variables take values in $[0,\infty]$. We use the extended-arithmetic convention

$$
0\cdot\infty=0.
$$

This convention applies in particular to zero-probability events and zero retention probabilities. We avoid cancellation of potentially infinite summands.

The distributional parameter governing the approximation is

$$
r=\min_{i\in I}\Pr(s_i\le b_i)>0.
$$

This is the minimum bilateral trade probability before imposing feasibility constraints. It may differ substantially from the probability that an item appears in the efficient allocation.

### 2.2 Common prices and seller acceptance

The mechanism announces a downward-closed menu $\mathcal H\subseteq\mathcal F$ containing the empty bundle and a price vector $p\ge0$.

Seller $i$ accepts precisely when $s_i\le p_i$. Let

$$
A(p,s)=\{i:s_i\le p_i\}.
$$

An accepting seller receives $p_i$ if the item is purchased and zero otherwise. Rejecting yields zero incremental utility.

For either possible purchase outcome following acceptance, accepting is weakly optimal whenever $p_i\ge s_i$, while rejecting is weakly optimal when $p_i<s_i$. The cutoff strategy therefore weakly dominates any alternative acceptance decision in the seller's decision problem.

The buyer observes her values, the announced mechanism and the set of accepting sellers. She chooses any

$$
Y\in\arg\max_{\substack{S\in\mathcal H\\S\subseteq A(p,s)}}
U(b,p;S).
$$

Every purchased item satisfies

$$
s_i\le p_i\le b_i.
$$

The first inequality follows from availability. The second follows because the buyer can delete an individually unprofitable item while preserving feasibility and availability.

Both sides therefore receive nonnegative incremental utility under the prescribed acceptance and purchase behavior.

Furthermore, for every realized bundle $Y$,

$$
\underbrace{\sum_{i\in Y}p_i}_{\text{buyer payment}}
=
\underbrace{\sum_{i\in I}p_i\mathbf 1_{\{i\in Y\}}}_{\text{seller receipts}}.
$$

This transfer identity holds for every bundle, independently of optimality or the history leading to the purchase. Budget balance is ex-post and strong.

### 2.3 Buyer information and uniformity over tie rules

The buyer needs only her own values, the announced prices and menu, and the set of accepting sellers to maximize utility.

For any availability history $A\subseteq I$, define

$$
\operatorname{response}(\mathcal H,p,b,A)
\in
\arg\max_{\substack{S\in\mathcal H\\S\subseteq A}}
U(b,p;S)
$$

using a fixed selection rule on finite sets of maximizers.

The supplied definition `response` provides such a choice. The property `CommonPost` includes optimality of this response at every availability history and measurability of the induced profile response

$$
(b,s)\longmapsto
\operatorname{response}(\mathcal H,p,b,A(p,s)).
$$

Thus the mechanism admits an implementable maximizing buyer strategy.

The welfare analysis uses a separate construction. For fixed $(\mathcal H,p)$, let

$$
\mathcal Y_{\mathcal H,p}(b,s)
=
\arg\max_{\substack{S\in\mathcal H\\S\subseteq A(p,s)}}
U(b,p;S),
$$

and define

$$
G_{\mathcal H,p}(b,s)=
\min_{Y\in\mathcal Y_{\mathcal H,p}(b,s)}
U(b,s;Y).
$$

Write

$$
W(\mathcal H,p)=\mathbb E[G_{\mathcal H,p}].
$$

This measurable lower envelope gives the social gain guaranteed under every maximizing choice.

The distinction between the lower envelope and an implementable buyer strategy matters. The welfare-minimizing maximizer may depend on exact seller costs, which the buyer does not observe. For example, under unit-demand feasibility, two available items can yield equal buyer utility while providing different social gains. Determining which purchase yields less social gain may require knowing the hidden costs.

The universal selector in the supplied theorem has the form

$$
Y:\mathrm{Profile}\longrightarrow 2^I.
$$

It may depend on the full profile, subject to the requirement that it selects a maximizing available bundle at every profile. This class includes every implementable maximizing buyer rule and also permits choices with additional information.

For every measurable such selector,

$$
W(\mathcal H,p)
\le
\mathbb E[U(b,s;Y(b,s))].
$$

For potentially nonmeasurable selectors, the analogous statement holds using the nonnegative lower integral employed in Lean. Section 6 discusses this convention further.

The proof establishes its estimates directly for $W(\mathcal H,p)$. Consequently, the mechanism is selected before the universal quantifier over maximizing choices.

### 2.4 Precise welfare guarantees

**Theorem 1. General downward-closed feasibility.**

Under the assumptions of Section 2.1, there exists a deterministic nonnegative price vector $q$ satisfying

$$
\boxed{
W^*\le(2K+3)(4m+5)W(\mathcal F,q).
}
$$

The full original feasibility family remains available to the buyer, subject only to seller acceptance.

**Theorem 2. Selectable feasibility.**

If $\mathcal F$ is $(\delta,\eta)$-selectable in the sense of Section 5.1, with $0<\delta,\eta\le1$, there exist a deterministic downward-closed menu $\mathcal M\subseteq\mathcal F$ containing the empty bundle and a deterministic nonnegative price vector $p$ satisfying

$$
\boxed{
\delta\eta W^*\le8K\,W(\mathcal M,p).
}
$$

In both statements, the first-best benchmark is computed using the original family $\mathcal F$. The two mechanisms may differ.

The displayed lower-envelope inequalities follow from the intermediate bounds in the supplied Lean development. The top-level declaration `resolution` expresses the resulting guarantees directly for arbitrary maximizing selectors using nonnegative lower integrals. In particular, its quantifier order is

$$
\exists\text{ deterministic mechanism}\quad
\forall\text{ maximizing purchase selectors}.
$$

Several further conclusions in this exposition are analytical deductions from the economic assumptions and the supplied estimates. These include the identification of `ProductLaw` with ordinary independent product distributions, the asymptotic conversions in Section 6.1, the almost-sure uniqueness observation in Section 6.4 and the example in Section 7.

## 3. Quantile reduction for arbitrary downward-closed families

The first step constructs a fixed price vector that captures a fraction of efficient surplus.

For each item define the crossing event

$$
C_i(p)=\{s_i\le p_i\le b_i\}.
$$

The associated expected benchmark is

$$
B(p)=\mathbb E\left[\sum_iX_i\mathbf 1_{C_i(p)}\right].
$$

An item contributes when it belongs to the efficient allocation and its common price lies between cost and value.

The objective of this stage is to prove that some deterministic $p\ge0$ satisfies

$$
\boxed{W^*\le(2K+3)B(p).}
\tag{1}
$$

### 3.1 Favorable quantiles and monotonicity

The proof treats the two sides symmetrically by orienting their coordinates. For a seller, the oriented coordinate is $s_i$. For a buyer, it is $-b_i$. In either orientation, a smaller coordinate is more favorable to trade.

Let $Z$ denote the oriented coordinate under consideration. Choose thresholds $q_j$, for $j\ge0$, satisfying

$$
\Pr(Z\le q_j)=2^{-(j+1)}.
$$

These thresholds exist under the stated marginal assumptions. Continuity of an ordinary marginal CDF excludes atoms. In particular,

$$
\begin{aligned}
\Pr(-b_i\le t)
&=\Pr(b_i\ge-t)\\
&=1-\Pr(b_i\le-t),
\end{aligned}
$$

where the last equality uses $\Pr(b_i=-t)=0$. The reflected buyer CDF is therefore continuous as well.

Because each coordinate is real-valued, its CDF approaches zero and one at the respective ends of the real line. The intermediate value theorem supplies each required quantile. Support gaps cause no difficulty because uniqueness of the threshold is unnecessary.

Each threshold represents a nonnegative actual price. In the seller orientation, a negative threshold would have favorable probability zero. In the buyer orientation, a negative actual price would have favorable probability one. Both contradict the prescribed quantile probability, which lies strictly between zero and one.

The efficient contribution $X_i$ is weakly increasing when the item's value rises or its cost falls, holding all other coordinates fixed.

To see this, suppose an efficient bundle contains $i$ before a strict improvement. Its objective increases, whereas every bundle omitting $i$ retains its original objective. Every subsequent maximizer must therefore contain $i$. The contribution of the retained item increases.

If the initial selected bundle omits $i$, its initial contribution is zero, which is already a lower bound on its subsequent contribution.

Equality of the coordinate leaves the entire profile and the fixed efficient selection unchanged.

### 3.2 Why independence can be used

Efficient membership generally depends on the item's own types. Factoring the inclusion event from those types would therefore be invalid.

The proof instead replaces the oriented coordinate by its cutoff $q_j$, leaving every other coordinate unchanged. Denote the resulting efficient contribution by $X_i^{(j)}$.

In the seller orientation, the replacement sets $s_i=q_j$. In the buyer orientation, it sets $b_i=-q_j$.

Because the original coordinate has been overwritten, $X_i^{(j)}$ depends exclusively on the complementary coordinates. Product independence gives

$$
\mathbb E[\mathbf 1_DX_i^{(j)}]
=
\Pr(D)\mathbb E[X_i^{(j)}]
$$

for every measurable event $D$ determined by the overwritten coordinate. This identity remains valid for infinite nonnegative expectations.

Let

$$
Q_j=\{Z\le q_j\},
\qquad
P_0=\Omega,
\qquad
P_j=Q_{j-1}\quad(j\ge1).
$$

The quantile probabilities and monotonicity of the CDF imply that $Q_j\subseteq P_j$. Moreover,

$$
\Pr(P_j)=2^{-j},
\qquad
\Pr(Q_j)=2^{-(j+1)}.
$$

In particular,

$$
\Pr(P_j\setminus Q_j)\le\Pr(Q_j).
$$

On $P_j\setminus Q_j$, replacing the coordinate by its cutoff improves the type, so

$$
X_i\le X_i^{(j)}.
$$

On $Q_j$, the actual type is at least as favorable as the cutoff. Moreover, if the cutoff allocation includes the item, downward closure implies that its gain at the cutoff is nonnegative.

In the seller orientation, this means $q_j\le b_i$, while $Q_j$ gives $s_i\le q_j$. In the buyer orientation, cutoff inclusion gives $s_i\le -q_j$, while $Q_j$ gives $-q_j\le b_i$.

On $Q_j$, a positive cutoff contribution therefore implies that the actual common price crosses.

Let $p^j$ denote the vector of actual prices represented by the $j$-th cutoffs in the chosen orientation, with item-specific thresholds understood. The monotonicity and crossing comparisons give

$$
\mathbf 1_{Q_j}X_i^{(j)}
\le X_i\mathbf 1_{C_i(p^j)}.
$$

We obtain

$$
\begin{aligned}
\mathbb E[\mathbf 1_{P_j\setminus Q_j}X_i]
&\le
\mathbb E[\mathbf 1_{P_j\setminus Q_j}X_i^{(j)}]\\
&=
\Pr(P_j\setminus Q_j)\mathbb E[X_i^{(j)}]\\
&\le
\Pr(Q_j)\mathbb E[X_i^{(j)}]\\
&=
\mathbb E[\mathbf 1_{Q_j}X_i^{(j)}]\\
&\le
\mathbb E[X_i\mathbf 1_{C_i(p^j)}].
\end{aligned}
$$

Since $Q_j\subseteq P_j$, the disjoint decomposition

$$
Q_j^c=P_j^c\cup(P_j\setminus Q_j)
$$

implies

$$
\mathbb E[\mathbf 1_{Q_j^c}X_i]
=
\mathbb E[\mathbf 1_{P_j^c}X_i]
+
\mathbb E[\mathbf 1_{P_j\setminus Q_j}X_i].
$$

Adding the contribution outside $P_j$ therefore gives

$$
\mathbb E[\mathbf 1_{Q_j^c}X_i]
\le
\mathbb E[\mathbf 1_{P_j^c}X_i]
+
\mathbb E[X_i\mathbf 1_{C_i(p^j)}].
$$

This implication uses addition and monotonicity of extended nonnegative expectations. It requires no cancellation of a potentially infinite summand.

Iterating from $P_0=\Omega$ gives

$$
\mathbb E[\mathbf 1_{Q_k^c}X_i]
\le
\sum_{j=0}^{k}
\mathbb E[X_i\mathbf 1_{C_i(p^j)}].
$$

The argument bounds efficient surplus outside the final favorable region by a finite sequence of fixed-price benchmarks.

### 3.3 Closing the residual region

Use $K+1$ cutoffs on each side, indexed by $j=0,\ldots,K$. By the definition of $K$,

$$
2^{-K}\le r/2.
$$

At the final cutoff, the favorable probability consequently satisfies the strict inequality

$$
\alpha=2^{-(K+1)}<r/2.
$$

Write $\ell_i$ for the final seller cutoff and $u_i$ for the actual price represented by the final buyer cutoff. Then

$$
\Pr(s_i\le\ell_i)=\Pr(b_i\ge u_i)=\alpha.
$$

Necessarily,

$$
\ell_i\le u_i.
$$

Otherwise, every realization satisfying $s_i\le b_i$ would satisfy either $s_i\le\ell_i$ or $b_i\ge u_i$. The probability of their union is at most $2\alpha<r$, contradicting the minimum trade probability.

Whenever both favorable events occur,

$$
s_i\le\ell_i\le u_i\le b_i,
$$

so the final buyer price crosses.

Let $p^{B,j}$ and $p^{S,j}$ denote the buyer and seller grid price vectors. Applying the preceding missed-surplus bounds to both orientations yields

$$
\begin{aligned}
\mathbb E[X_i]
&\le
\sum_{j=0}^{K}
\mathbb E[X_i\mathbf 1_{C_i(p^{B,j})}]\\
&\quad+
\sum_{j=0}^{K}
\mathbb E[X_i\mathbf 1_{C_i(p^{S,j})}]\\
&\quad+
\mathbb E[X_i\mathbf 1_{C_i(p^{B,K})}].
\end{aligned}
$$

The additional final buyer term accounts for profiles where both favorable events occur. Profiles outside both favorable sets may be counted twice, which is harmless because all contributions are nonnegative.

Summing across items gives

$$
W^*
\le
\sum_{j=0}^{K}B(p^{B,j})
+
\sum_{j=0}^{K}B(p^{S,j})
+
B(p^{B,K}).
$$

Choose a price vector maximizing $B$ among the finitely many grid vectors. Every candidate is nonnegative. The number of terms in the preceding estimate, counting the repeated final term, is

$$
2(K+1)+1=2K+3.
$$

This proves (1).

## 4. Recovering actual purchases on the full menu

The benchmark $B(p)$ still uses complete information. The buyer need not choose the efficient items whose prices cross.

Define the matched efficient bundle

$$
D=S^*\cap\{i:s_i\le p_i\le b_i\}.
$$

It is feasible by downward closure and available at prices $p$. Its total gain decomposes as

$$
\sum_{i\in D}(b_i-s_i)
=
\sum_{i\in D}(b_i-p_i)
+
\sum_{i\in D}(p_i-s_i).
$$

The buyer can choose $D$, so her maximal utility dominates the first term. The social gain of every maximizing purchase dominates that buyer utility because accepting sellers receive nonnegative surplus on purchased items.

More generally, for every available feasible bundle $S$,

$$
U(b,p;S)\le G_{\mathcal F,p}(b,s).
$$

Indeed, if $Y$ is any maximizing purchase, then

$$
U(b,p;S)
\le U(b,p;Y)
\le U(b,p;Y)+U(p,s;Y)
=U(b,s;Y).
$$

Taking the minimum over maximizing purchases establishes the claim.

Let the expected seller contribution of the matched efficient bundle be

$$
\sigma=\mathbb E\left[\sum_{i\in D}(p_i-s_i)\right].
$$

Consequently,

$$
B(p)\le W(\mathcal F,p)+\sigma.
\tag{2}
$$

The remaining challenge is to recover the seller contribution $\sigma$ through another common-price mechanism.

### 4.1 Discounting and intermediate contributions

For the remainder of the profilewise discount and upper-tail arguments, work on the probability-one event on which all buyer values and seller costs are nonnegative. The resulting inequalities can be integrated using almost-everywhere monotonicity.

Since costs are nonnegative on this event and $p\ge0$,

$$
0\le \sum_{i\in D}(p_i-s_i)
\le \sum_{i\in D}p_i
\le\sum_i p_i.
$$

It follows that

$$
0\le\sigma\le\sum_i p_i<\infty.
$$

This finiteness permits the proof to choose monetary thresholds even when $W^*$ is infinite.

Set

$$
L=\frac{\sigma}{2n},
\qquad
t_j=2^jL,
\qquad
q_i(t)=\max\{0,p_i-t\}.
$$

Consider $j=0,\ldots,m$, and define

$$
M=\max_{0\le j\le m}W(\mathcal F,q(t_j)).
$$

Every discounted vector is nonnegative, and the full original menu remains in place.

Items in $D$ whose seller contributions are below $L$ contribute at most

$$
nL=\frac{\sigma}{2}
$$

in total.

Consider next the items in $D$ satisfying

$$
t\le p_i-s_i<2t,
$$

where $t\ge0$.

For any such item,

$$
0\le s_i\le p_i-t,
$$

so the discount truncation at zero has no effect and

$$
q_i(t)=p_i-t\ge s_i.
$$

The seller remains willing to trade. Since $b_i\ge p_i$,

$$
b_i-q_i(t)\ge t.
$$

The entire corresponding subset of $D$ remains feasible by downward closure. Its seller contribution at the original prices is at most twice its buyer utility at the discounted prices.

Optimal buyer utility, and hence guaranteed social gain, dominates that discounted buyer utility. Thus

$$
\sum_{\substack{i\in D\\t\le p_i-s_i<2t}}
(p_i-s_i)
\le
2G_{\mathcal F,q(t)}
$$

almost surely.

Applying this estimate to the $m$ successive intervals with lower endpoints $t_0,\ldots,t_{m-1}$ gives

$$
\mathbb E\left[
\sum_{\substack{i\in D\\p_i-s_i<T}}(p_i-s_i)
\right]
\le\frac{\sigma}{2}+2mM,
\qquad
T=2^mL.
\tag{3}
$$

By the definition of $m$,

$$
2^m\ge2n,
$$

and therefore

$$
T\ge\sigma.
$$

### 4.2 The upper tail and excluding competitors

The largest seller contributions require a separate argument because their magnitudes can substantially exceed the discount.

If $\sigma\le2M$, the desired seller-recovery estimate already follows. This case includes $\sigma=0$ and $M=\infty$.

Suppose instead that

$$
2M<\sigma\le T.
$$

In particular, $T>0$ and $M<\infty$.

For each item define a local weight

$$
\omega_i=(p_i-s_i)
\mathbf 1_{\{\{i\}\in\mathcal F,\ b_i\ge p_i,\ p_i-s_i\ge T\}}.
$$

Every matched item with seller contribution at least $T$ is counted by $\omega_i$. Indeed, membership of the item in $D$ implies singleton feasibility by downward closure.

Consequently,

$$
\sum_{\substack{i\in D\\p_i-s_i\ge T}}(p_i-s_i)
\le\sum_i\omega_i.
$$

The definition of $\omega_i$ removes efficient membership from the test. The weight now depends only on item $i$'s two coordinates. This change is essential for the independence argument below.

At prices $q(T)$, let $E_i$ be the event that some available feasible bundle excluding $i$ provides buyer utility at least $T$. More precisely,

$$
E_i=
\left\{
\begin{array}{l}
\exists S\in\mathcal F,\quad
S\subseteq A(q(T),s),\\
i\notin S,\quad U(b,q(T);S)\ge T
\end{array}
\right\}.
$$

Because every candidate bundle in this event excludes $i$, the event depends only on the other items. Its availability and utility tests use neither $b_i$ nor $s_i$.

Whenever $E_i$ occurs, guaranteed social gain is at least $T$. Consequently,

$$
T\Pr(E_i)
\le W(\mathcal F,q(T))
\le M<T/2.
$$

It follows that

$$
\Pr(E_i^c)>\frac12.
$$

By independence of the item block from its complement,

$$
\mathbb E[\omega_i\mathbf 1_{E_i^c}]
=
\Pr(E_i^c)\mathbb E[\omega_i]
\ge\frac12\mathbb E[\omega_i].
$$

Now suppose $\omega_i>0$. On the nonnegative-type event, the discount calculation from Section 4.1 shows that the singleton $\{i\}$ is available at prices $q(T)$ and supplies buyer utility at least $T$.

If $E_i$ fails, every maximizing bundle must include $i$. A maximizing bundle omitting $i$ would itself be an available excluding competitor with utility at least $T$.

The realized social contribution of this forced purchase satisfies

$$
b_i-s_i\ge p_i-s_i=\omega_i.
$$

These forced inclusions hold simultaneously for every qualifying item. All other purchased items have nonnegative social gain. Hence

$$
\sum_i\omega_i\mathbf 1_{E_i^c}
\le G_{\mathcal F,q(T)}
$$

almost surely.

Taking expectations gives

$$
\begin{aligned}
\sum_i\mathbb E[\omega_i]
&\le 2\sum_i\mathbb E[\omega_i\mathbf 1_{E_i^c}]\\
&\le2W(\mathcal F,q(T))\\
&\le2M.
\end{aligned}
$$

This bounds the expected contribution of all matched items in the upper tail.

### 4.3 Completing the full-menu argument

Combining the upper-tail estimate with (3) yields

$$
\sigma\le\frac{\sigma}{2}+2mM+2M.
$$

The quantity $\sigma$ is finite, so cancellation of $\sigma/2$ is justified. We conclude that

$$
\boxed{\sigma\le4(m+1)M.}
\tag{4}
$$

The same bound holds in the previously separated case $\sigma\le2M$.

Choose a discounted vector attaining $M$. Then choose between that vector and the original vector $p$ according to which has greater expected guaranteed gain. Denote the resulting vector by $q$.

Equations (1), (2) and (4) give

$$
\begin{aligned}
W^*
&\le(2K+3)B(p)\\
&\le(2K+3)\bigl(W(\mathcal F,p)+\sigma\bigr)\\
&\le(2K+3)\bigl(1+4(m+1)\bigr)W(\mathcal F,q).
\end{aligned}
$$

Therefore,

$$
\boxed{
W^*\le(2K+3)(4m+5)W(\mathcal F,q).
}
$$

The mechanism uses one deterministic nonnegative common price per item. The menu remains $\mathcal F$ throughout.

This proves Theorem 1.

## 5. Selectable feasibility and the dimension-independent guarantee

The selectable argument takes a different route from the full-menu proof. It chooses item prices individually and uses selectability to control competition among the items whose prices cross.

Efficient inclusion probabilities are collectively feasible because they arise from a distribution over feasible bundles. Bilateral crossing probabilities need not satisfy the same feasibility constraints. Independent retention brings the latter within the former. The pricing problem is to meet this capacity constraint while preserving enough bilateral surplus.

The following notation will be useful.

| Symbol | Meaning |
|---|---|
| $X_i$ | Efficient contribution of item $i$ |
| $z_i$ | Probability that the efficient allocation includes $i$ |
| $h_i(p)$ | Bilateral crossing probability at scalar price $p$ |
| $g_i(p)$ | Unconditional expected gain contributed by crossing at price $p$ |
| $a_i$ | Auxiliary retention probability from the pricing lemma |
| $t_i$ | Retention probability $\delta a_i$ used in the auxiliary experiment |
| $Z,V$ | Oriented coordinates for the bilateral pricing argument |
| $\mathcal R(t)$ | Efficient residual at an oriented cutoff $t$ |
| $C$ | Random retained set |
| $R_{\mathrm{act}}$ | Set of retained items whose prices cross |
| $\mathcal A_i$ | Event that item $i$ is addable relative to the active set |
| $\Gamma_i$ | Welfare credit assigned to item $i$ |

### 5.1 Selectability

Let

$$
P(\mathcal F)=
\operatorname{conv}\{\mathbf 1_S:S\in\mathcal F\}
$$

be the feasible incidence polytope.

For a downward-closed submenu $\mathcal H$, an item $i$ is **addable relative to $R$** if

$$
\forall S\in\mathcal H,\qquad
S\subseteq R\implies S\cup\{i\}\in\mathcal H.
$$

The family $\mathcal F$ is $(\delta,\eta)$-selectable if, for every $z\in P(\mathcal F)$, there exists a distribution over nonempty downward-closed submenus $\mathcal H\subseteq\mathcal F$ with the following property.

Draw $\mathcal H$ from that distribution and independently draw a random set $R$ containing each item $i$ independently with probability $\delta z_i$. For every $i$,

$$
\Pr(i\text{ is addable to }\mathcal H
\text{ relative to }R)\ge\eta.
$$

The same witness distribution must work for every item. Assume $0<\delta,\eta\le1$.

Every witness contains the empty bundle because it is nonempty and downward closed. This condition is explicitly included in the supplied definition of admissible submenus.

Set

$$
z_i=\Pr(i\in S^*).
$$

For each $S\in\mathcal F$, assign weight

$$
w_S=\Pr(S^*=S).
$$

These weights are nonnegative and sum to one. Moreover,

$$
z_i=\sum_{\substack{S\in\mathcal F\\i\in S}}w_S,
$$

so

$$
z=\sum_{S\in\mathcal F}w_S\mathbf 1_S.
$$

Thus $z\in P(\mathcal F)$, and the selectability hypothesis applies to the efficient incidence vector.

### 5.2 The item-pricing lemma

For a scalar price $p$, define

$$
h_i(p)=\Pr(s_i\le p\le b_i),
$$

and

$$
g_i(p)=
\mathbb E[(b_i-s_i)\mathbf 1_{\{s_i\le p\le b_i\}}].
$$

The central pricing lemma constructs, for every item $i$, a price $p_i\ge0$ and an auxiliary retention probability $a_i\in[0,1]$ such that

$$
\boxed{
a_ih_i(p_i)\le z_i,
\qquad
\mathbb E[X_i]\le8K\,a_ig_i(p_i).
}
\tag{5}
$$

The first inequality controls the probability that an item will compete for feasibility. The second retains sufficient expected welfare.

If $z_i=0$, then the efficient allocation includes $i$ only on a null event. Hence $\mathbb E[X_i]=0$.

Taking $p_i=a_i=0$ satisfies both inequalities. The formal argument uses the extended-arithmetic convention $0\cdot\infty=0$ and requires no separate finiteness estimate for bilateral gains.

Under the present marginal assumptions, $g_i(0)$ in fact vanishes. Nonnegative seller costs and continuity imply

$$
\Pr(s_i\le0)=\Pr(s_i=0)=0.
$$

The crossing event at price zero is therefore null, giving

$$
g_i(0)=0
$$

even when the buyer value has infinite expectation.

For the remainder of the pricing argument, fix an item with $z_i>0$ and suppress its index where convenient.

#### The geometry of residual surplus

On efficient inclusion, the item's gain from trade is the length of the interval $[s,b]$.

For a seller cutoff $\ell$, consider the portion of this interval above $\ell$. Its length is

$$
[b-\max\{\ell,s\}]_+,
$$

where $[x]_+=\max\{x,0\}$.

For a buyer cutoff $u$, consider the portion below $u$. Its length is

$$
[\min\{u,b\}-s]_+.
$$

When $\ell\le u$, these portions cover the entire gains-from-trade interval. In the case $s\le\ell\le u\le b$, they overlap.

```text
s             ℓ              u              b
|-------------|--------------|--------------|
              |----- seller residual -------|
|------ buyer residual ------|
```

The pricing argument will recover each portion separately through a sequence of marginal quantiles. Section 5.3 will show that the final cutoffs satisfy the required ordering.

#### Oriented coordinates and residual surplus

Fix one orientation and define $Z$, $V$ and the actual price $\pi(t)$ by

| Orientation | $Z$ | $V$ | $\pi(t)$ |
|---|---:|---:|---:|
| Seller | $s$ | $b$ | $t$ |
| Buyer | $-b$ | $-s$ | $-t$ |

In either orientation,

$$
V-Z=b-s,
$$

and the actual price crosses precisely when

$$
Z\le t\le V.
$$

Write

$$
F_Z(t)=\Pr(Z\le t),
\qquad
h(t)=h_i(\pi(t)),
\qquad
g(t)=g_i(\pi(t)),
\qquad
z=z_i.
$$

Independence gives

$$
h(t)=F_Z(t)\Pr(V\ge t).
$$

Both factors are continuous under the marginal assumptions, so $h$ is continuous. It need not be monotone.

Let $J=\{i\in S^*\}$. Define the efficient residual above an oriented cutoff $t$ by

$$
\mathcal R(t)=\mathbf 1_J[V-\max\{t,Z\}]_+.
$$

This single definition represents both geometric portions described above.

For every $L\le t$,

$$
\mathcal R(L)\le\mathbf 1_J(t-L)+\mathcal R(t).
$$

Indeed, increasing the cutoff from $L$ to $t$ can reduce the residual by at most $t-L$ on efficient inclusion and has no effect outside $J$.

Taking expectations gives the displacement estimate

$$
\mathbb E[\mathcal R(L)]
\le z(t-L)+\mathbb E[\mathcal R(t)].
\tag{6}
$$

This estimate requires no independence between efficient inclusion and the item's types.

#### Two bilateral estimates

The first estimate bounds the contribution from the opposite coordinate above the cutoff.

On $\{Z\le t\}$, whenever $V\ge t$,

$$
V-t\le V-Z.
$$

When $V<t$, the positive part $(V-t)_+$ vanishes. Independence therefore yields

$$
\begin{aligned}
F_Z(t)\mathbb E[(V-t)_+]
&=
\mathbb E[\mathbf 1_{\{Z\le t\}}(V-t)_+]\\
&\le g(t).
\end{aligned}
\tag{7}
$$

For the second estimate, suppose $L\le t$ and

$$
F_Z(t)\le2F_Z(L).
$$

On the rectangle $\{Z\le L,\ V\ge t\}$, the price crosses and

$$
V-Z\ge t-L.
$$

The probability of this rectangle is

$$
F_Z(L)\Pr(V\ge t)
\ge\frac12h(t).
$$

Consequently,

$$
h(t)(t-L)\le2g(t).
\tag{8}
$$

Estimate (7) controls a marginal surplus multiplied by a favorable-event probability. Estimate (8) controls the monetary displacement of a cutoff.

The relevant comparison in (8) concerns marginal probabilities. No bound on the ratio of the two monetary cutoffs is required.

#### The residual estimate on an ordinary grid interval

Consider consecutive oriented quantiles $L\le U$ satisfying

$$
F_Z(U)=2F_Z(L).
$$

For every $t\in[L,U]$,

$$
F_Z(t)\le2F_Z(L),
\qquad
F_Z(U)\le2F_Z(t).
$$

The first inequality permits application of (8). The second is essential for controlling the residual itself.

Define

$$
A=\{Z\le U\}.
$$

Outside $A$, we have $Z>U$, and hence

$$
\mathcal R(U)=\mathbf 1_J[V-Z]_+=X_i.
$$

Every residual is bounded by the efficient contribution. On $A$, we also have

$$
\mathcal R(t)\le(V-t)_+.
$$

Combining these observations gives the pointwise inequality

$$
\mathcal R(t)\le\mathbf 1_A(V-t)_++\mathcal R(U).
$$

The event $A$ depends only on $Z$, while $(V-t)_+$ depends only on the opposite coordinate. By independence and (7),

$$
\begin{aligned}
\mathbb E[\mathcal R(t)]
&\le
F_Z(U)\mathbb E[(V-t)_+]
+\mathbb E[\mathcal R(U)]\\
&\le
2F_Z(t)\mathbb E[(V-t)_+]
+\mathbb E[\mathcal R(U)]\\
&\le
2g(t)+\mathbb E[\mathcal R(U)].
\end{aligned}
\tag{9}
$$

This is the critical residual estimate. It carries forward the efficient contribution outside the preceding favorable region. In particular, it avoids dividing by $F_Z(t)$, which can be arbitrarily small.

#### Choosing a price on an ordinary grid interval

We now show that each ordinary interval supplies an actual nonnegative price $\pi(t)$ and a retention probability $a\in[0,1]$ satisfying

$$
ah(t)\le z
$$

and

$$
\mathbb E[\mathcal R(L)]
\le\mathbb E[\mathcal R(U)]+4a g(t).
\tag{10}
$$

There are two cases.

**Case 1. The upper endpoint satisfies $h(U)\le z$.**

If $h(L)\le z$, choose $t=L$. Otherwise, continuity of $h$ and the endpoint comparisons supply some $t\in[L,U]$ with

$$
h(t)=z.
$$

In either situation, take $a=1$. We have $h(t)\le z$, together with either $t=L$ or $h(t)=z$.

If $t=L$, the displacement term in (6) vanishes. If $h(t)=z$, estimate (8) gives

$$
z(t-L)=h(t)(t-L)\le2g(t).
$$

Thus in both situations,

$$
z(t-L)\le2g(t).
$$

Combining (6) and (9),

$$
\begin{aligned}
\mathbb E[\mathcal R(L)]
&\le z(t-L)+\mathbb E[\mathcal R(t)]\\
&\le2g(t)+2g(t)+\mathbb E[\mathcal R(U)]\\
&=\mathbb E[\mathcal R(U)]+4g(t).
\end{aligned}
$$

This proves (10) with $a=1$.

The represented actual price is nonnegative. At $t=L$, this follows from the grid-quantile argument in Section 3.1. At an interpolated cutoff satisfying $h(t)=z>0$, a negative actual price would have zero crossing probability because seller costs are almost surely nonnegative.

**Case 2. The upper endpoint satisfies $h(U)>z$.**

Choose

$$
t=U,
\qquad
a=\frac{z}{h(U)}.
$$

Then $0<a<1$ and

$$
ah(U)=z.
$$

Using (6) and (8) directly,

$$
\begin{aligned}
\mathbb E[\mathcal R(L)]
&\le z(U-L)+\mathbb E[\mathcal R(U)]\\
&=ah(U)(U-L)+\mathbb E[\mathcal R(U)]\\
&\le2a g(U)+\mathbb E[\mathcal R(U)]\\
&\le4a g(U)+\mathbb E[\mathcal R(U)].
\end{aligned}
$$

The preceding residual $\mathbb E[\mathcal R(U)]$ enters with coefficient one. The thinning factor applies only to the newly recovered bilateral surplus.

The actual price $\pi(U)$ is nonnegative because $h(U)>z>0$.

This completes the ordinary-interval recurrence.

#### The initial interval

The first grid cutoff $L=q_0$ satisfies

$$
F_Z(L)=\frac12.
$$

There is no preceding grid residual available at this stage. Instead, choose a finite endpoint $U\ge L$ satisfying

$$
h(U)\le z.
$$

Such an endpoint exists because $V$ is real-valued and

$$
h(U)\le\Pr(V\ge U)\longrightarrow0
$$

as $U\to\infty$. This argument uses no moment assumption.

For this initial interval, take $A=\Omega$ and use the identically zero function in place of the preceding residual. For every $t\in[L,U]$,

$$
1\le2F_Z(t)
$$

and

$$
F_Z(t)\le1=2F_Z(L).
$$

Since $\mathcal R(t)\le(V-t)_+$, the analogue of (9) becomes

$$
\begin{aligned}
\mathbb E[\mathcal R(t)]
&\le\mathbb E[(V-t)_+]\\
&\le2F_Z(t)\mathbb E[(V-t)_+]\\
&\le2g(t).
\end{aligned}
$$

Because $h(U)\le z$, the unthinned construction from Case 1 applies. It supplies $t=L$ or $h(t)=z$, giving

$$
\mathbb E[\mathcal R(L)]\le4g(t).
\tag{11}
$$

The auxiliary endpoint $U$ need not itself represent a nonnegative actual price, particularly in the reflected buyer orientation. The selected price is nevertheless nonnegative. It is either the grid price represented by $L$ or a price with strictly positive crossing probability.

#### Accumulating the grid estimates

Use the $K$ cutoffs

$$
q_0,q_1,\ldots,q_{K-1},
\qquad
F_Z(q_j)=2^{-(j+1)}.
$$

The decreasing quantile probabilities imply

$$
q_{j+1}\le q_j.
$$

The initial interval yields (11). Each of the remaining $K-1$ intervals has endpoints

$$
L=q_j,\qquad U=q_{j-1}
$$

and supplies the recurrence (10).

For each interval, let $(p_j,a_j)$ denote the actual price and retention probability selected there. Each pair satisfies

$$
p_j\ge0,\qquad
0\le a_j\le1,\qquad
a_jh_i(p_j)\le z_i.
$$

Repeated application of the recurrence gives

$$
\mathbb E[\mathcal R(q_{K-1})]
\le4\sum_{j=0}^{K-1}a_jg_i(p_j).
$$

Choose a pair maximizing $a_jg_i(p_j)$ among these finitely many candidates. Then

$$
\mathbb E[\mathcal R(q_{K-1})]
\le4K\,a g_i(p).
\tag{12}
$$

This argument remains valid for extended expectations, since it uses only finite sums, multiplication by nonnegative constants and comparison of finitely many candidate values.

Applying (12) separately to the two orientations gives a recoverable residual on each side with factor $4K$.

### 5.3 Combining the two orientations

At the final quantile of the selectable construction,

$$
\alpha=2^{-K}\le r/2.
$$

Let $\ell$ be the final seller cutoff and $u$ the actual price represented by the final buyer cutoff. Thus

$$
\Pr(s\le\ell)=\Pr(b\ge u)=\alpha.
$$

We again need

$$
\ell\le u.
$$

Here equality in the probability bound $\alpha\le r/2$ is possible, so the elementary union bound alone does not provide a strict contradiction.

Suppose instead that $\ell>u$. The event $s\le b$ would be contained in

$$
\{s\le\ell\}\cup\{b\ge u\}.
$$

Independence of $s$ and $b$ gives

$$
\begin{aligned}
\Pr(s\le b)
&\le\Pr(s\le\ell\text{ or }b\ge u)\\
&=2\alpha-\alpha^2\\
&<2\alpha\\
&\le r.
\end{aligned}
$$

The strict inequality follows from $\alpha>0$. This contradicts the minimum trade probability. Therefore $\ell\le u$.

On efficient inclusion, the final seller and buyer residuals are respectively

$$
\mathcal R_S=[b-\max\{\ell,s\}]_+
$$

and

$$
\mathcal R_B=[\min\{u,b\}-s]_+.
$$

Outside efficient inclusion, both residuals and $X_i$ vanish.

Suppose first that $s>\ell$. Then

$$
\mathcal R_S=[b-s]_+=b-s
$$

on efficient inclusion.

If $b<u$, the buyer residual similarly satisfies

$$
\mathcal R_B=[b-s]_+=b-s.
$$

In the remaining case,

$$
s\le\ell\le u\le b,
$$

and therefore

$$
\begin{aligned}
\mathcal R_S+\mathcal R_B
&=(b-\ell)+(u-s)\\
&=(b-s)+(u-\ell)\\
&\ge b-s.
\end{aligned}
$$

Consequently, at every profile,

$$
X_i\le\mathcal R_S+\mathcal R_B.
$$

By (12), there exist admissible price-retention pairs $(p_S,a_S)$ and $(p_B,a_B)$ such that

$$
\begin{aligned}
\mathbb E[X_i]
&\le\mathbb E[\mathcal R_S]+\mathbb E[\mathcal R_B]\\
&\le4K\,a_Sg_i(p_S)+4K\,a_Bg_i(p_B).
\end{aligned}
$$

Keeping the pair with greater retained bilateral gain gives

$$
\mathbb E[X_i]\le8K\,a_ig_i(p_i),
$$

with

$$
p_i\ge0,\qquad
0\le a_i\le1,\qquad
a_ih_i(p_i)\le z_i.
$$

This completes the proof of the item-pricing lemma (5).

The distinction between the two quantile constructions is worth emphasizing. The full-menu argument uses $K+1$ cutoffs in each orientation, which gives a strict probability bound at its final cutoff. The selectable argument uses $K$ cutoffs, and independence supplies the strict contradiction needed at the possible boundary $2^{-K}=r/2$.

### 5.4 From independent activation to forced purchases

The item-pricing lemma supplies a deterministic vector $p$ and auxiliary retention probabilities $a_i$.

For the moment, retain each item independently with probability

$$
t_i=\delta a_i.
$$

Let $C$ denote the retained set.

Draw a witness menu $\mathcal H$ from the distribution supplied by selectability for the efficient incidence vector $z$.

More precisely, draw the type profile, witness menu and vector of independent retention coins according to the product of their three respective laws. The witness distribution depends on the ex ante incidence vector $z$, which is deterministic. In particular, the witness is independent of the entire realized type profile.

An item is active when it is retained and its price crosses. Define

$$
R_{\mathrm{act}}
=
\{i\in C:s_i\le p_i\le b_i\}.
$$

The retention decisions are independent, and the bilateral crossing events depend on disjoint item blocks. Thus the active set has independent inclusion probabilities

$$
\rho_i
=
\delta a_ih_i(p_i)
\le\delta z_i.
$$

The supplied argument derives this law through finite Bernoulli lotteries and independence of the underlying type blocks.

#### Monotonicity of addability

For fixed $\mathcal H$ and $i$, addability is preserved when the active set shrinks. Indeed, if $R'\subseteq R$, every submenu member contained in $R'$ is also contained in $R$.

A coupling makes the resulting probability comparison explicit. Draw independent random variables $U_i$ uniformly distributed on $[0,1]$, independently of the witness, and define

$$
R_\rho=\{i:U_i\le\rho_i\},
\qquad
R_z=\{i:U_i\le\delta z_i\}.
$$

Because $\rho_i\le\delta z_i$ for every item,

$$
R_\rho\subseteq R_z
$$

at every realization.

Addability relative to $R_z$ therefore implies addability relative to $R_\rho$. These two sets have the required independent Bernoulli inclusion laws.

Averaging over the witness distribution and applying selectability gives

$$
\Pr(i\text{ is addable relative to }R_{\mathrm{act}})
\ge\eta.
$$

The coupling is an analytical explanation of the finite-lottery monotonicity expressed by `lottery_antitone`.

#### Independence of the addability test from the item's own gain

The next observation permits this probability bound to be combined with the item's own expected gain.

For every $\mathcal H,R,i$,

$$
\operatorname{Addable}(\mathcal H,R,i)
\iff
\operatorname{Addable}(\mathcal H,R\setminus\{i\},i).
$$

One implication follows from monotonicity under shrinking.

For the other implication, suppose addability holds after deleting $i$. If a submenu member $S\subseteq R$ already contains $i$, then $S\cup\{i\}=S$ is feasible automatically. Otherwise, $S\subseteq R\setminus\{i\}$, and the assumed addability applies.

Therefore the addability test for $i$ depends only on the other items' activation decisions and the witness menu. Under the joint product experiment specified above, it is independent of item $i$'s retention coin and bilateral types.

Let $\mathcal A_i$ denote the event that $i$ is addable relative to the active set. Define its welfare credit by

$$
\Gamma_i=
\mathbf 1_{\{i\in C\}}
\mathbf 1_{\mathcal A_i}
\mathbf 1_{\{s_i\le p_i\le b_i\}}
(b_i-s_i).
$$

Independence gives

$$
\begin{aligned}
\mathbb E[\Gamma_i]
&=\delta a_i g_i(p_i)\Pr(\mathcal A_i)\\
&\ge\delta\eta\,a_i g_i(p_i).
\end{aligned}
\tag{13}
$$

These expectations average over types, retention and the witness distribution.

The corresponding Lean argument first fixes the witness and retained set when integrating over types. It then averages over the independent retention lottery and finally over the witness distribution. The witness weights are fixed independently of realized types. This integration order uses that independence. For example, when the seller cost is zero and the buyer value and price both equal one, the buyer may decline a socially beneficial trade. Strict buyer profitability rules out this tie.

#### Addability forces purchases

Now fix a realization of $\mathcal H$ and $C$. The buyer's announced menu is

$$
\mathcal H|_C
=
\{S\in\mathcal H:S\subseteq C\}.
$$

Every maximizing purchase $Y$ under this menu satisfies

$$
Y\subseteq R_{\mathrm{act}}.
$$

Indeed, purchased items are retained, available and individually weakly profitable to the buyer.

Consider a retained, crossing, addable item $i$ with

$$
b_i>p_i.
$$

If a maximizing purchase omitted $i$, addability would imply that $Y\cup\{i\}$ belongs to $\mathcal H$. It would also remain retained and available.

Adding $i$ would strictly increase buyer utility, contradicting maximality. Every such item must therefore appear in every maximizing purchase.

For each fixed $i$,

$$
\Pr(b_i=p_i)=0
$$

by continuity of the buyer marginal. Since there are finitely many items, almost surely no buyer value equals its posted price.

On this probability-one event, all positive welfare credits correspond to forced purchases. All remaining purchased items have nonnegative social gain. Hence

$$
\sum_i \Gamma_i
\le G_{\mathcal H|_C,p}
$$

almost surely for each fixed witness and retained set.

Summing (13) and averaging over the auxiliary randomization yields

$$
\mathbb E_{\mathcal H,C}
\left[W(\mathcal H|_C,p)\right]
\ge
\delta\eta\sum_i a_i g_i(p_i).
\tag{14}
$$

### 5.5 Eliminating the auxiliary randomization

Every realization of the witness and retained set produces a deterministic submenu

$$
\mathcal H|_C
=
\{S\in\mathcal H:S\subseteq C\}.
$$

This family is downward closed, contains the empty bundle and is contained in $\mathcal F$.

The collection of all admissible submenus of $\mathcal F$ is finite and nonempty, since $\mathcal F$ itself belongs to it. Choose a submenu $\mathcal M$ maximizing expected guaranteed gain at the constructed price vector $p$.

Its performance dominates every term in the average (14). Therefore,

$$
W(\mathcal M,p)
\ge
\delta\eta\sum_i a_i g_i(p_i).
\tag{15}
$$

This conclusion remains valid if some of the extended expectations are infinite. A finite collection of extended nonnegative numbers has a maximum, and the expectation of a finite lottery cannot exceed that maximum.

Summing the item-pricing lemma (5) gives

$$
W^*
=
\sum_i\mathbb E[X_i]
\le
8K\sum_i a_i g_i(p_i).
$$

Combining this inequality with (15) establishes

$$
\begin{aligned}
\delta\eta W^*
&\le
8K\left(\delta\eta\sum_i a_i g_i(p_i)\right)\\
&\le8K\,W(\mathcal M,p).
\end{aligned}
$$

Thus

$$
\boxed{
\delta\eta W^*\le8K\,W(\mathcal M,p).
}
$$

The original family $\mathcal F$ defines first best. The selected menu and prices are deterministic and announced before types are realized. The retention coins and the witness lottery serve only in the existence proof.

This proves Theorem 2.

## 6. Rates, measure theory and scope

### 6.1 Growth of the approximation factors

The supplied Lean definitions give

$$
\begin{aligned}
\texttt{reductionFactor}(r)&=2(K+1)+1=2K+3,\\
\texttt{sellerFactor}(n)&=4(m+1),\\
\texttt{generalFactor}(r,n)&=(2K+3)(4m+5),\\
\texttt{selectableFactor}(r)&=8K.
\end{aligned}
$$

The selectable theorem places $\delta\eta$ on the first-best side of its inequality. Since both parameters are positive and finite, the corresponding approximation factor is $8K/(\delta\eta)$.

Because $0<r\le1$ and $n\ge1$,

$$
\log_2(2/r)=1+\log_2(1/r)\ge1
$$

and

$$
\log_2(2n)=1+\log_2 n\ge1.
$$

The ceiling bounds therefore give

$$
K\le2+\log_2(1/r),
\qquad
m\le2+\log_2 n.
$$

Consequently,

$$
2K+3\le7+2\log_2(1/r)
$$

and

$$
4m+5\le13+4\log_2 n.
$$

The full-menu factor satisfies

$$
\begin{aligned}
(2K+3)(4m+5)
&\le
\bigl(7+2\log_2(1/r)\bigr)
\bigl(13+4\log_2 n\bigr)\\
&=
O\bigl((1+\log n)(1+\log(1/r))\bigr).
\end{aligned}
$$

Similarly,

$$
\frac{8K}{\delta\eta}
\le
\frac{16+8\log_2(1/r)}{\delta\eta}
=
O\left(\frac{1+\log(1/r)}{\delta\eta}\right).
$$

These are the two requested approximation rates.

For the numerical comparison in Section 1, take $n=1$ and $r=1/2$. Then

$$
K=2,\qquad m=1,
$$

giving

$$
(2K+3)(4m+5)=7\cdot9=63.
$$

At $\delta\eta=0.1$, the selectable factor is

$$
\frac{8K}{\delta\eta}=\frac{16}{0.1}=160.
$$

The constant floors matter near $r=1$ and $n=1$. A literal factor proportional to $\log(1/r)$ alone would vanish at $r=1$, which cannot serve as a general approximation factor.

The supplied Lean declarations specify the exact integer factors and establish the power bounds used in the proofs. The displayed asymptotic conversions are elementary arithmetic consequences supplied here.

### 6.2 Product distributions

The supplied definition `ProductLaw` expresses independence of complementary coordinate blocks.

The profile space is

$$
\mathrm{Profile}
=
\mathbb R^{\{\mathrm{buyer},\mathrm{seller}\}\times I},
$$

equipped with its product measurable structure.

For a set $J$ of buyer and seller coordinates, an event uses $J$ if its membership is unchanged whenever those coordinates are held fixed. The product-law condition requires

$$
\Pr(A\cap B)=\Pr(A)\Pr(B)
$$

whenever $A$ and $B$ are measurable and use $J$ and $J^c$, respectively.

Ordinary product distributions on the finite collection of real coordinates satisfy this condition.

To see why, take a measurable event $A$ determined by $J$. Let $\pi_J$ be the coordinate projection onto the $J$-coordinate space. Define a measurable embedding $e_J$ by retaining the coordinates in $J$ and setting every complementary coordinate to zero.

The event

$$
A_J=e_J^{-1}(A)
$$

is measurable in the $J$-coordinate space. Since $A$ uses only $J$,

$$
A=\pi_J^{-1}(A_J).
$$

The analogous representation applies to any measurable event $B$ determined by $J^c$.

Independence of the two coordinate projections under the product distribution gives

$$
\Pr(A\cap B)=\Pr(A)\Pr(B).
$$

Conversely, the event formulation implies the usual finite-coordinate independence statements by repeatedly separating disjoint blocks. In particular, for measurable one-coordinate events $A_1,\ldots,A_k$ using distinct coordinates,

$$
\Pr\left(\bigcap_{j=1}^k A_j\right)
=
\prod_{j=1}^k\Pr(A_j).
$$

This identifies the assumed product law with the economic product-distribution model on the finite profile space.

The supplied development takes the event-based property as a hypothesis and does not separately formalize this identification through Mathlib's `Measure.pi`.

The proof uses product independence at several distinct points.

- In the quantile reduction, a coordinate event is independent of the efficient contribution evaluated after that coordinate has been replaced.
- In the upper-tail argument, an item's local weight is independent of the event that an excluding competitor exists.
- In the selectable pricing argument, the two oriented bilateral coordinates are independent.
- In the activation argument, crossing events for distinct items use disjoint coordinate blocks.
- In the welfare-credit calculation, the addability test for an item uses only the other items' activation decisions once its own activation has been erased.

None of these steps assumes that efficient membership itself is independent of the item's types.

### 6.3 Extended expectations

All welfare quantities used in the estimates are nonnegative. The formal development represents them in the extended nonnegative reals

$$
\mathbb R_{\ge0}\cup\{\infty\}.
$$

The operation `ENNReal.ofReal` maps a real quantity to its nonnegative part in this space. For efficient contributions, crossing gains and posted social gains, the relevant quantities are already nonnegative under the conditions in which they are used.

For example,

$$
X_i
=
\mathbf 1_{\{i\in S^*\}}[b_i-s_i]_+
=
\mathbf 1_{\{i\in S^*\}}(b_i-s_i),
$$

where the second equality follows from downward closure and efficiency.

Finite sums of measurable nonnegative functions can be exchanged with integration. Independence of a measurable event $A$ from a nonnegative measurable function $f$ gives

$$
\mathbb E[\mathbf 1_A f]
=
\Pr(A)\mathbb E[f],
$$

including when $\mathbb E[f]=\infty$.

One way to see this is to establish the identity first for nonnegative simple functions and then approximate $f$ from below. The supplied declaration `independent_gate` obtains the same identity through the distribution of $f$ under the restricted measure.

The convention $0\cdot\infty=0$ ensures that zero-probability events and zero retention probabilities are handled consistently.

The quantile-band argument adds nonnegative contributions without subtracting infinite quantities. The selectable residual recurrence likewise uses addition, monotonicity and finite comparisons.

The full-menu argument converts an expected monetary quantity into a real discount scale only after establishing

$$
\sigma\le\sum_i p_i<\infty.
$$

The cancellation in seller recovery is therefore legitimate. No analogous finiteness assumption is imposed on first-best welfare or bilateral expected gains.

If $W^*=\infty$, either welfare inequality forces the corresponding guaranteed posted welfare to be infinite as well, since the approximation constants are finite and the selectability parameters are positive.

### 6.4 Measurability and buyer strategies

The finite feasible family allows measurable selection through comparisons of bundle surpluses.

For a fixed bundle, surplus is a measurable finite sum of coordinate differences. The event that a bundle is available is measurable, and the event that it maximizes utility can be written as a finite combination of availability tests and measurable surplus comparisons.

For instance, write

$$
\mathcal D(b,s)=
\{S\in\mathcal H:S\subseteq A(p,s)\}.
$$

For any fixed bundle $S$, the event that $S$ maximizes buyer utility is

$$
\begin{aligned}
&\{S\in\mathcal D(b,s)\}\\
&\quad\cap
\bigcap_{T\subseteq I}
\left(
\{T\notin\mathcal D(b,s)\}
\cup
\{U(b,p;T)\le U(b,p;S)\}
\right).
\end{aligned}
$$

Each event in this finite expression is measurable.

A fixed choice function on the finite set of maximizing bundles therefore generates a measurable selector. This applies both to the efficient allocation and to the induced posted response.

The welfare lower envelope $G_{\mathcal H,p}$ is measurable because it is the finite minimum of the eligible welfare values, with ineligible bundles assigned $+\infty$.

The supplied top-level theorem quantifies over every profile-dependent maximizing selector, without adding a selector-measurability hypothesis. For an arbitrary such selector $Y$, the formal right-hand side uses Lean's nonnegative lower integral

$$
\int^- \operatorname{realized}(Y,x)\,d\mu(x).
$$

Pointwise domination gives

$$
G_{\mathcal H,p}(x)
\le
\operatorname{realized}(Y,x).
$$

Monotonicity of the lower integral consequently yields

$$
W(\mathcal H,p)
\le
\int^- \operatorname{realized}(Y,x)\,d\mu(x).
$$

For measurable selectors, this is the usual extended expected-welfare guarantee. In particular, it applies to the implementable response that uses buyer values and seller acceptance decisions.

There is also a useful analytical observation about ties. Fix distinct bundles $S$ and $T$ and choose a coordinate $i$ in their symmetric difference. Conditional on all other buyer coordinates, equality of their utilities at fixed prices determines at most one value of $b_i$.

Independence and continuity give this event probability zero. A finite union over bundle pairs shows that distinct bundles almost surely have distinct buyer utilities.

Consequently, all maximizing selectors agree almost surely with the measurable response. A selector that differs on a subset of the null tie event need not be measurable in the original, potentially incomplete, measurable space. It is nevertheless almost everywhere equal to the measurable response.

This observation is a mathematical consequence of the economic assumptions and is separate from the supplied formal lower-envelope argument.

The lower-envelope proof has the advantage that its mechanism choice is explicitly uniform over maximizing choices without requiring a preliminary uniqueness theorem.

### 6.5 Scope and interpretation

Several qualifications determine the precise content of the result.

- **Menu restrictions.** The general theorem preserves the full original feasibility family. The selectable theorem permits a preannounced downward-closed restriction. Both use the original family for first best.

- **Nonempty witnesses.** Every selectability witness must contain the empty bundle. If the witness family itself were empty, the universal addability condition would hold vacuously for every item. The resulting definition would fail to express the intended feasibility guarantee.

- **Seller behavior.** Welfare is evaluated under cutoff acceptance, including acceptance at equality. The cutoff strategy is weakly dominant in the stated seller decision problem. Transfer balance holds for every purchase outcome independently of seller behavior.

- **Buyer information.** An implementable optimal response uses only values, prices, the menu and the acceptance set. The analytical welfare guarantee additionally covers maximizing selectors that use more information.

- **Distributional assumptions.** Atomic marginals, correlated coordinates and zero minimum trade probability lie outside the established result. Continuity supplies exact marginal quantiles, continuous crossing probabilities and the absence of fixed-price buyer indifference with positive probability.

- **Dimension dependence.** The selectable factor has no explicit dependence on $n$ when $r,\delta,\eta$ are held fixed. Changes in these parameters across economies can change the factor.

- **Market structure.** The argument concerns one constrained-additive buyer and one seller per item. It provides no corresponding multiple-buyer theorem.

- **Computation.** The result is existential. Maximization over candidate prices and admissible submenus establishes deterministic existence without a computational efficiency guarantee.

These qualifications resolve the relevant ambiguities in the working formulation of the question.

## 7. A nonvacuous example

Suppose all buyer values and seller costs are independently uniform on $[0,1]$, and let

$$
\mathcal F=2^I.
$$

Every item is feasible independently of the others. The minimum bilateral trade probability is

$$
r=\Pr(s_i\le b_i)=\frac12.
$$

Expected first-best gain per item is

$$
\begin{aligned}
\mathbb E[(b_i-s_i)_+]
&=\int_0^1\int_0^b(b-s)\,ds\,db\\
&=\int_0^1\frac{b^2}{2}\,db\\
&=\frac16.
\end{aligned}
$$

Thus

$$
W^*=\frac n6.
$$

At common prices $p_i=1/2$, a seller accepts precisely when $s_i\le1/2$. Since the buyer faces the full powerset, she purchases every available item with strictly positive buyer utility.

An item is therefore purchased whenever

$$
s_i\le\frac12<b_i,
$$

apart from the null event of buyer indifference.

Expected realized gain per item is

$$
\begin{aligned}
\int_{1/2}^1\int_0^{1/2}(b-s)\,ds\,db
&=
\int_{1/2}^1\left(\frac b2-\frac18\right)\,db\\
&=\frac18.
\end{aligned}
$$

Consequently,

$$
W(\mathcal F,p)=\frac n8,
$$

giving the approximation ratio

$$
\frac{W^*}{W(\mathcal F,p)}
=
\frac{n/6}{n/8}
=
\frac43.
$$

Every traded item generates a buyer payment of $1/2$ and an equal seller receipt. Both agents receive nonnegative incremental utility on every trade.

The full powerset itself is a deterministic selectability witness with $\delta=\eta=1$. Every item can be added to every bundle, so the addability probability is one for every admissible incidence vector.

Both theorem branches therefore apply to a positive-welfare instance satisfying the distributional, feasibility and implementation requirements.

This calculation is an analytical example outside the supplied Lean development. It uses no simulation.

## 8. Attribution and verification status

Yang Cai, Kira Goldner, Steven Ma and Mingfei Zhao (2021) introduced the dyadic probability split and the Result I decomposition and approximation rates under split pricing.

The supplied FE-201 argument addresses the additional requirement that the buyer and seller face a common per-item price. The resulting transfer identity achieves ex-post strong budget balance while preserving both asymptotic approximation guarantees under the specified model.

The mathematical conclusions are

$$
\boxed{
W^*\le
(2K+3)(4m+5)W(\mathcal F,q)
}
$$

for arbitrary nonempty downward-closed families, and

$$
\boxed{
\delta\eta W^*\le8K\,W(\mathcal M,p)
}
$$

for selectable families with nonempty witnesses.

The corresponding approximation rates are

$$
O\bigl((1+\log n)(1+\log(1/r))\bigr)
$$

and

$$
O\left(\frac{1+\log(1/r)}{\delta\eta}\right).
$$

The top-level declaration `resolution` combines `arbitrary_downward_closed` and `selectable_bound`. Its quantifier order preserves deterministic mechanism choice before the universal quantifier over maximizing purchase rules in both branches.

The mathematical exposition above reconstructs the estimates from the supplied Lean source, including quantile reduction from the marginal assumptions, seller recovery, the selectable residual recurrence, price nonnegativity, independent activation and deterministic menu selection.

Harbor compiled the full source offline with Lean 4.36.0. The axiom report for `resolution` lists only `propext`, `Classical.choice` and `Quot.sound`. The [first import](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Real/Basic.lean) exists at the pinned Mathlib revision. Human review remains pending. No Comparator replay or priority claim is implied.

**Source attribution**

Yang Cai, Kira Goldner, Steven Ma and Mingfei Zhao (2021), [Result I and surrounding discussion](https://par.nsf.gov/servlets/purl/10471409#page=2).

---

## Appendix A. Correspondence with the supplied Lean declarations

The following table identifies the principal declarations supporting each part of the exposition. Names are given relative to the relevant `FE201`, `FE201.Pricing` and `FE201.General` namespaces. The combined declaration `resolution` is at the top level.

| Mathematical component | Principal declarations |
|---|---|
| Feasibility and surplus | `Menu`, `Downward`, `surplus`, `Maximizes`, `Downward.empty_of_nonempty`, `exists_maximizer`, `surplus_split` |
| Itemwise implications of optimality | `Maximizes.item_le`, `Maximizes.must_include`, `exists_strict_first_best` |
| Type space and distributional hypotheses | `Profile`, `value`, `cost`, `Uses`, `ProductLaw`, `ContinuousCDF`, `NonnegativeTypes` |
| Efficient allocation and first best | `pick`, `winners`, `best`, `best_spec`, `efficient`, `firstBest`, `share`, `firstBest_eq` |
| Minimum trade probability | `tradeRate`, `minimum_item`, `minimumRate`, `minimumRate_spec`, `TradeFloor`, `minimum_floor` |
| Seller incentives and availability | `sellerUtility`, `seller_cutoff_dominates`, `accepts`, `restrictTo`, `Posted`, `exists_posted` |
| Feasible menu restrictions | `restrictTo_subset`, `Downward.restrictTo`, `empty_mem_restrictTo` |
| Individual rationality and transfer balance | `buyerPayment`, `sellerReceipt`, `Posted.item_bounds`, `Posted.individual_rationality`, `strong_budget_balance` |
| Implementable buyer response | `response`, `CommonPost`, `common_post` |
| Measurable finite selection | `finite_test`, `measurable_surplus`, `measurable_best_event`, `measurable_available`, `measurable_posted`, `measurable_realized` |
| Uniform welfare guarantee | `guarantee`, `measurable_guarantee`, `guarantee_le`, `le_guarantee`, `utility_le_guarantee`, `meanGain`, `meanGain_le` |
| Continuous marginal quantiles | `cdf_no_atom`, `ContinuousMarginals`, `oriented_continuity`, `some_upper_cut`, `exists_cut`, `quantile_grid`, `grid_price_nonneg` |
| Oriented coordinates | `orient`, `score`, `good`, `price`, `measurable_score`, `measurable_good` |
| Monotonicity of efficient contributions | `retained`, `share_improves` |
| Coordinate replacement and independence | `pivot`, `measurable_pivot`, `pivot_comparisons`, `independent_gate`, `pivot_factor` |
| Quantile band estimates | `Pricing.scale`, `Pricing.scale_step`, `scale_bounds`, `prev`, `band_mass`, `step_bound`, `missed_bound` |
| General quantile reduction | `separator`, `item_reduction`, `captured`, `benchmark`, `captureMean`, `sum_captured`, `sum_grid`, `quantile_reduction` |
| Captured-surplus decomposition | `matched`, `matched_feasible`, `matched_gain`, `sellerPortion`, `sellerMean`, `split_capture`, `capture_le` |
| Finite seller contribution | `seller_finite` |
| Discount estimates | `discount`, `discount_spec`, `lowerItems`, `upperItems`, `belowAmount`, `seller_partition`, `below_small`, `double_below`, `amount`, `below_grid`, `levels_pow` |
| Upper-tail recovery | `itemBlock`, `competitor`, `competitor_uses`, `qualifies`, `tailWeight`, `tailWeight_local`, `seller_tail`, `guarded`, `competitor_markov`, `tail_vs_guard`, `guarded_le`, `tail_estimate` |
| Full-menu conclusion | `seller_recovery`, `full_menu_bound`, `arbitrary_downward_closed` |
| Efficient incidence polytope | `chosenSet`, `incidence`, `InPolytope`, `outcome`, `efficient_average`, `incidence_feasible` |
| Bilateral crossing and oriented prices | `hit`, `hitValue`, `gross`, `oppositeValue`, `oriented_gain`, `hit_orient_iff`, `hit_rectangle`, `rectangle_measure`, `hit_measure`, `continuous_hit`, `positive_hit_price` |
| Residual estimates | `residue`, `measurable_residue`, `rowValue`, `residue_le_share`, `residue_le_row`, `residue_full`, `residue_shift`, `row_covered`, `displacement_covered`, `residue_row_bound` |
| Interval price selection | `Pricing.thin`, `Pricing.thin_spec`, `interpolate_hit`, `capped_fraction`, `Admissible`, `Recoverable`, `slab_price`, `low_crossing_endpoint` |
| Two-sided item pricing | `accumulate`, `grid_recovery`, `closed_separator`, `share_two_sides`, `ranks_succ`, `item_price` |
| Selectability and nonempty witnesses | `Addable`, `Addable.shrink`, `addable_erase_iff`, `empty_family_addable`, `Addable.singleton`, `submenus`, `Selectable` |
| Independent Bernoulli lotteries | `mass`, `lottery`, `lottery_insert`, `lottery_const`, `lottery_mono`, `lottery_antitone`, `lottery_own`, `mix_thinning` |
| Independent retention and activation | `active`, `live`, `live_insert`, `live_erase`, `liveEvent`, `liveProb`, `uses_liveEvent`, `liveProb_insert`, `active_law` |
| Forced purchases | `forced`, `Posted.forced_subset`, `Posted.forced_gain_le`, `erase_self_event`, `insert_self_prob` |
| Welfare credits | `credit`, `measurable_credit`, `creditMean`, `credit_expectation`, `credit_le`, `credit_total`, `credit_average` |
| Deterministic submenu selection | `bound_one_witness`, `menu_recovery`, `selectable_bound` |
| Extended nonnegative integration | `independent_gate`, `sum_expectations`, `sum_measurable`, `seller_finite`, `meanGain_le` |
| Exact approximation constants | `ranks`, `ranks_weak`, `ranks_bound`, `levels`, `levels_pow`, `reductionFactor`, `sellerFactor`, `generalFactor`, `selectableFactor` |
| Combined theorem | `resolution` |

## Appendix B. Exact constants and proof dependencies

The two arguments share the economic primitives, the construction of marginal quantiles, the extended-integral framework and the lower-envelope treatment of buyer choices.

Their remaining estimates have distinct dependencies.

### B.1 Full-menu branch

The quantile reduction gives

$$
W^*\le(2K+3)B(p).
$$

The matched-bundle decomposition gives

$$
B(p)\le W(\mathcal F,p)+\sigma.
$$

Seller recovery supplies a discounted vector $q'$ satisfying

$$
\sigma\le4(m+1)W(\mathcal F,q').
$$

Choosing the better of $p$ and $q'$ gives

$$
\begin{aligned}
W^*
&\le(2K+3)\bigl(1+4(m+1)\bigr)W(\mathcal F,q)\\
&=(2K+3)(4m+5)W(\mathcal F,q).
\end{aligned}
$$

The proof uses $K+1$ quantiles per orientation and $m+1$ candidate discounts. Neither step changes the original feasible menu.

### B.2 Selectable branch

The oriented residual construction provides a factor $4K$ on each side of an item's gains-from-trade interval.

Combining the two residuals and keeping the better price-retention pair yields

$$
\mathbb E[X_i]\le8K\,a_ig_i(p_i),
\qquad
a_ih_i(p_i)\le z_i.
$$

The activation, addability and deterministic menu arguments give

$$
\delta\eta\sum_i a_ig_i(p_i)
\le W(\mathcal M,p).
$$

Summing the itemwise pricing estimate and applying the menu bound yields

$$
\delta\eta W^*
\le8K\,W(\mathcal M,p).
$$

The proof uses $K$ quantiles per orientation. The factor $\delta$ arises from independent retention, and the factor $\eta$ arises from the selectability guarantee.

### B.3 Uniformity over maximizing choices

For either selected mechanism $(\mathcal H,p)$, every maximizing selector $Y$ satisfies the pointwise inequality

$$
G_{\mathcal H,p}(b,s)
\le U(b,s;Y(b,s)).
$$

Consequently,

$$
W(\mathcal H,p)
\le
\int^-\operatorname{realized}(Y,x)\,d\mu(x).
$$

The mechanism is chosen using $W(\mathcal H,p)$, which is defined independently of $Y$. Passing to any maximizing selector therefore preserves the established approximation factor.

This final step supplies the quantifier order required in both branches of `resolution`.
