# Truthful multiunit auctions beyond half of optimal welfare

**FE-228 · Lean checked · Human review pending**

*An exposition of the supplied mathematical argument and its Lean declarations*

## 1. The question and the result

Consider an auctioneer selling $m$ identical indivisible units to $n$ privately informed bidders. Each bidder may have an arbitrary nondecreasing valuation for the number of units received. The auctioneer can elicit individual values through queries, but a complete description of an arbitrary bidder's preferences contains $m$ positive-quantity values.

Can dominant-strategy incentive compatibility be reconciled with a welfare approximation strictly better than one half and a query complexity polynomial in the number of bidders and the logarithm of supply?

The supplied mathematical argument gives a negative answer. Its central result is considerably more precise than the asymptotic impossibility.

**Theorem (value-query lower bound).** Fix integers $n\geq2$ and $m\geq1$, and a real number $\alpha>1/2$. Every deterministic, feasible, dominant-strategy truthful value-query mechanism guaranteeing at least an $\alpha$ fraction of optimal welfare on every admissible profile has some input on which it makes at least $2m$ value queries.

More strongly, **for every designated pair of distinct bidders**, there exists a profile on which the mechanism queries every positive-quantity value of both bidders. The profile may depend on the designated pair.

For two bidders and $1/2<\alpha\leq1$, the lower bound is exact. Complete elicitation uses $2m$ queries and supports efficient allocation with truthful payments. For $\alpha>1$, the welfare guarantee itself is impossible on profiles with positive optimal welfare, so the lower bound holds vacuously.

The economic argument proceeds through the restrictions that incentive compatibility and welfare approximation jointly impose on bidders' price menus. Fix a designated pair of bidders and set all remaining reports to zero. When $m\geq2$, the proof constructs a profile at which both bidders of the resulting two-bidder rule are indifferent among all quantities at their respective normalized menu prices.

Every positive coordinate of either valuation can then be changed individually in a way that forces a different allocation. Deterministic implementation consequently requires querying all those coordinates.

When $m=1$, a separate argument establishes the same coordinate sensitivity directly, without requiring simultaneous indifference.

The principal formal declarations are `MultiUnit.Mechanism.queries_pair`, `MultiUnit.Mechanism.query_lower_bound` and the final theorem `resolution`.

**Verification status.** Lean 4.36.0 checked the lower bound. See section 10 for the replay.

## 2. Economic environment and information structure

Bidder $i$'s type is a function

$$
v_i:\{0,\ldots,m\}\longrightarrow\mathbb R_{\geq0}
$$

satisfying $v_i(0)=0$ and $v_i(k)\leq v_i(k+1)$ whenever $k<m$. There are no restrictions on successive marginal values. In particular, threshold demands, increasing marginal values and arbitrarily large jumps in value are admissible.

An outcome consists of integer quantities $q_i\geq0$ and real payments $p_i$, with

$$
\sum_{i=1}^{n}q_i\leq m.
$$

The auctioneer may leave units unassigned.

Bidder $i$'s utility is quasilinear,

$$
U_i=v_i(q_i)-p_i.
$$

Dominant-strategy incentive compatibility (DSIC) requires that for every true valuation $v_i$, alternative admissible report $d_i$, and fixed opposing reports $v_{-i}$,

$$
\begin{aligned}
&v_i(q_i(v_i,v_{-i}))-p_i(v_i,v_{-i})\\
&\qquad\geq
v_i(q_i(d_i,v_{-i}))-p_i(d_i,v_{-i}).
\end{aligned}
$$

Neither individual rationality nor restrictions on the signs of payments are imposed.

Social welfare excludes transfers. Writing

$$
W(v,q)=\sum_i v_i(q_i),
$$

the approximation condition is

$$
W(v,q(v))\geq\alpha
\max_{\substack{k_i\in\mathbb N\\\sum_i k_i\leq m}}
W(v,k).
$$

The formalization equivalently compares the mechanism's welfare with $\alpha$ times the welfare of every feasible allocation. The maximum exists because the feasible allocation set is finite and nonempty.

A value query specifies a bidder $i$ and a quantity $j\in\{0,\ldots,m\}$, and returns $v_i(j)$. The mechanism may choose subsequent questions adaptively. Its final allocation and payments must both be determined by the resulting answers.

Formally, a deterministic plan maps a finite history of answers to either a further question or a complete outcome. Storing answers suffices because the plan and preceding answers determine the preceding questions. The Lean representation stores the most recent answer first.

The mechanism must terminate after finitely many queries on every admissible profile. No termination condition is required on histories inconsistent with every admissible profile. Pointwise termination alone imposes no uniform bound on execution lengths.

Computational operations between questions are unrestricted. Thus the theorem concerns information acquisition even when computation itself is free.

The relevant declarations are `Report`, `Profile`, `Question`, `reply`, `Outcome`, `Plan`, `Executes`, `Mechanism`, and the predicates `Mechanism.Feasible`, `Mechanism.Truthful` and `Mechanism.Guarantees`.

The constant extension of reports beyond $m$ is a formal convenience. `Report.truncated` constructs such an extension for every normalized monotone finite valuation. Nonnegativity follows from normalization and monotonicity, as expressed in `Report.nonneg`.

## 3. Recovering prices from truthful behavior

Begin with two bidders, called $A$ and $B$, and denote their reports by $a$ and $b$. The structure `Duel` collects feasibility, truthfulness, the assumption $\alpha>1/2$ and the approximation guarantee. Its operation `Duel.flip` exchanges the bidders.

We write both allocated quantities in the conventional profile order as $q_A(a,b)$ and $q_B(a,b)$. In Lean, each `Rule` takes the bidder's own report first, so these quantities are represented by `G.A.qty a b` and `G.B.qty b a`, respectively. The same convention applies to payments.

Fix $B$'s report $b$. Normalize $A$'s payment by subtracting the payment associated with reporting the zero valuation,

$$
c(a,b)=p_A(a,b)-p_A(0,b).
$$

This transformation leaves every incentive comparison unchanged.

Truthfulness for the zero type implies

$$
c(a,b)\geq0.
$$

Conversely, a bidder of type $a$ can always report zero and receive nonnegative value at zero normalized charge. Consequently,

$$
a(q_A(a,b))-c(a,b)\geq0.
$$

These inequalities concern normalized charges. They impose no additional participation or payment assumptions on the original auction.

For $1\leq k\leq m$ and $x\geq0$, define the flat threshold valuation

$$
F_k(x)(j)=
\begin{cases}
0,&j<k,\\
x,&j\geq k.
\end{cases}
$$

If $\alpha x>b(m)$, bidder $A$ reporting $F_k(x)$ must receive at least $k$ units. Otherwise realized welfare is at most $b(m)$, despite the feasible benchmark awarding $k$ units to $A$ and zero to $B$.

In particular, $x=2b(m)+1$ suffices because $\alpha>1/2$. Define $P_b(k)$ as the normalized charge paid by this high flat report, and set $P_b(0)=0$.

This price has an important interpretation. It is the minimum normalized charge among all reports obtaining **at least** $k$ units. Indeed, the high flat type values every such outcome equally. A cheaper report obtaining at least $k$ units would be a profitable deviation.

It follows that $P_b$ is nondecreasing. As the required quantity increases, the set of reports obtaining at least that quantity can only shrink.

Moreover, any type $a$ can deviate to the high flat report. Monotonicity of $a$ therefore gives

$$
a(q_A(a,b))-c(a,b)\geq a(k)-P_b(k)
$$

for every $k\leq m$.

Taking $k=q_A(a,b)$ yields

$$
c(a,b)\leq P_b(q_A(a,b)).
$$

The minimum-charge property gives the reverse inequality, so

$$
c(a,b)=P_b(q_A(a,b)).
$$

Therefore the allocated quantity satisfies the menu condition

$$
\boxed{
q_A(a,b)\in
\arg\max_{0\leq j\leq m}\{a(j)-P_b(j)\}.
}
\tag{1}
$$

Write $Q_a$ for $B$'s analogous menu, with normalized prices determined by $A$'s report.

The construction avoids assuming that every exact quantity can be attained through some report. Monotonicity of valuations makes the option of obtaining at least a specified quantity sufficient.

Two consequences will be useful throughout the proof.

- If a flat type $F_k(x)$ receives at least $k$ units, then $P_b(k)\leq x$.
- If that type receives fewer than $k$ units, then $x\leq P_b(k)$.

The first follows from nonnegative normalized utility and the minimum-charge property. For the second, a price strictly below $x$ would give a strictly positive utility option, whereas receiving fewer than $k$ units produces zero value and a nonnegative charge.

*Declaration trace.* `Rule.charge`, `probe`, `Rule.price`, `Duel.ic`, `Duel.charge_nonneg`, `Duel.ir`, `Duel.forced_flat`, `Duel.probe_wins`, `Duel.price_zero`, `Duel.price_min`, `Duel.price_mono`, `Duel.menu_lb`, `Duel.charge_eq_price`, `Duel.menu`, `Duel.flat_price_le` and `Duel.flat_price_ge`.

### Roadmap for the price argument

Our objective is to construct two strictly increasing valuations that coincide with their respective price menus. At such a profile, every quantity yields zero normalized utility. A small change to a single valuation coordinate can then make the original allocation strictly suboptimal.

The difficulty is that the mechanism determines the menus, and we have assumed very little about their form.

The next four sections establish enough structure to construct the desired profile.

1. **Section 4** studies the additional price of acquiring the entire supply when the opposing bidder reports a threshold valuation.
2. **Section 5** shows that certain combinations of changes in the two bidders' additional prices would violate feasibility or welfare approximation.
3. **Section 6** uses these exclusions to prove that the additional prices are linear, with reciprocal coefficients shared across compatible demands.
4. **Section 7** uses those coefficients to recover the complete menus of a carefully chosen pair of complementary valuations.

The crucial economic observation is that acquiring the entire supply excludes the opposing bidder altogether. This creates a direct connection between one bidder's menu comparison and the other bidder's ability to obtain positive value.

## 4. Welfare restrictions on the price of acquiring everything

Assume henceforth, until the separate treatment of one unit, that $m\geq2$. Fix positive demands $k,l$ satisfying $k+l\leq m$. Call such demands compatible.

Because $\alpha>1/2$, around every positive number one can find an open interval $I=(L,H)$ satisfying

$$
0<L<H<2\alpha L.
\tag{2}
$$

Indeed, given $t>0$, first choose $L$ strictly between $t/(2\alpha)$ and $t$, and then choose $H$ strictly between $t$ and $2\alpha L$.

The proof calls such an interval a `Band`.

Whenever $a(k),b(l)\in I$, compatibility and the welfare guarantee imply

$$
W(a,b)\geq\alpha(a(k)+b(l))>H,
\tag{3}
$$

where $W(a,b)$ denotes welfare at the mechanism's allocation.

In particular, when both reports are flat threshold valuations with heights in $I$, both demands must be met. Serving either bidder alone produces welfare below $H$.

Introduce a second family of reports,

$$
S_k(x,X)(j)=
\begin{cases}
0,&j<k,\\
x,&k\leq j<m,\\
X,&j=m,
\end{cases}
\qquad X\geq x\geq0.
$$

These valuations distinguish an intermediate purchase from acquiring the entire supply.

Define the opposing price differences

$$
\begin{aligned}
D(y)&=P_{F_l(y)}(m)-P_{F_l(y)}(k),\\
E(x)&=Q_{F_k(x)}(m)-Q_{F_k(x)}(l).
\end{aligned}
\tag{4}
$$

Both are nonnegative by menu monotonicity.

The economic meaning of $D(y)$ is the additional normalized payment needed to move from the option of obtaining at least $k$ units to acquiring everything, when the opposing bidder reports $F_l(y)$. The function $E(x)$ measures the corresponding price difference for the other bidder.

These differences connect the two menus. A step bidder's decision about whether to acquire everything determines whether the opposing flat bidder can obtain its demand. That decision, in turn, reveals an inequality about the opposing bidder's price.

For $x,y\in I$, the price $P_{F_l(y)}(k)$ is strictly below $x$. To see this, lower $x$ slightly to some $r\in I$ with $r<x$. Both flat demands must still be served, so

$$
P_{F_l(y)}(k)\leq r<x.
$$

The intermediate option therefore gives the step type $S_k(x,X)$ strictly positive normalized utility.

If $X>x+D(y)$, the full-supply option gives even greater utility,

$$
X-P_{F_l(y)}(m)>
x-P_{F_l(y)}(k)>0.
$$

Every smaller quantity either gives zero value or yields utility at most that of the intermediate option. Hence (1) implies

$$
X>x+D(y)
\quad\Longrightarrow\quad
q_A(S_k(x,X),F_l(y))=m.
\tag{5}
$$

If instead $x\leq X<x+D(y)$, acquiring everything is strictly inferior to the intermediate option. Bidder $A$ receives fewer than $m$ units and contributes welfare at most $x<H$. Equation (3) forces $B$ to obtain positive value.

These observations bound $B$'s price against the step report,

$$
\begin{array}{ll}
X>x+D(y)
&\Longrightarrow Q_{S_k(x,X)}(l)\geq y,\\[2mm]
x\leq X<x+D(y)
&\Longrightarrow Q_{S_k(x,X)}(l)\leq y.
\end{array}
\tag{6}
$$

In the first case, feasibility forces $B$ to receive zero units, so its flat demand loses. In the second case, positive value requires $B$ to receive at least $l$ units, so its flat demand wins.

The proof uses only strict comparisons of the two options, leaving behavior at indifference unrestricted.

Two further bounds will matter,

$$
\boxed{0<D(y)\leq2y,\qquad y>0.}
\tag{7}
$$

For the lower bound, first establish the stronger inequality

$$
D(y)\geq H-x
\qquad\text{whenever }x,y\in I.
$$

If this failed, one could choose $X$ strictly between $x+D(y)$ and $H$. Equation (5) would award everything to $A$, yielding welfare $X<H$, contrary to (3).

Choosing a band containing $y>0$ and setting $x=y$ proves strict positivity.

For the upper bound, a bidder demanding all units with flat height $2y$ must win against $F_l(y)$, since $2\alpha y>y$. Its full-supply price is at most $2y$, and the intermediate price is nonnegative.

The same reasoning gives the corresponding bounds for $E$.

*Declaration trace.* `Compatible`, `Band.around`, `Duel.welfare_large`, `Duel.flat_partner`, `Duel.step_partner`, `Duel.flat_split`, `Duel.flat_price_lt`, `Duel.gap`, `Duel.cut_high`, `Duel.above_price`, `Duel.below_price`, `Duel.gap_floor`, `Duel.gap_pos` and `Duel.gap_cap`.

## 5. The central restriction on opposing price increments

The indispensable step is proving that the price differences in (4) have reciprocal slopes.

The proof first develops two comparisons that extend the flat-opponent analysis to more general reports $v$. These comparisons allow information obtained from a flat report to constrain the menu faced against a step report.

Throughout this section, the intermediate and comparison heights $h,x,x',y,y',r,z$ belong to a common band $I=(L,H)$ whenever they occur in the same construction. The full-supply heights $X,Y$ need only satisfy the indicated inequalities and the monotonicity requirements of their step reports. They may lie outside the band.

### Lower comparison

For compatible demands $k,l$, the lower comparison is

$$
\begin{gathered}
h,y\in I,\qquad y<v(l),\qquad h\leq P_v(k)\\
\Longrightarrow\quad
h+D(y)\leq P_v(m).
\end{gathered}
\tag{8}
$$

Suppose the conclusion fails. Since $D(y)>0$, choose a full-supply height $X$ satisfying

$$
\max\{h,P_v(m)\}<X<h+D(y).
$$

Against $v$, the step type $S_k(h,X)$ strictly prefers acquiring everything. Its normalized utility from doing so is positive, whereas every intermediate quantity gives utility at most

$$
h-P_v(k)\leq0.
$$

Quantities below $k$ also give nonpositive normalized utility.

But the second implication of (6) gives

$$
Q_{S_k(h,X)}(l)\leq y<v(l).
$$

Bidder $B$ therefore has a strictly positive utility option and must obtain positive value. This contradicts feasibility because $A$ receives all units.

### Upper comparison

The upper comparison is

$$
\begin{gathered}
h,y\in I,\qquad v(l)\in I,\qquad
v(j)=0\ \text{for }j<l,\\
v(m-k)<y,\qquad P_v(k)<h\\
\Longrightarrow\quad
P_v(m)\leq P_v(k)+D(y).
\end{gathered}
\tag{9}
$$

If this fails, choose $X$ satisfying

$$
h+D(y)<X<h+P_v(m)-P_v(k).
$$

Against $v$, bidder $A$ with report $S_k(h,X)$ has a strictly profitable intermediate option because $P_v(k)<h$. Hence it receives at least $k$ units.

The upper bound on $X$ gives

$$
X-P_v(m)<h-P_v(k),
$$

so it receives fewer than $m$ units.

Its realized value is therefore $h<H$. Equation (3) forces $B$ to receive positive value, hence at least $l$ units. Feasibility bounds $B$'s quantity by $m-k$.

Yet the first implication of (6) places $B$'s price for $l$ units at least at $y$. Writing $q_B$ for its allocated quantity, nonnegative normalized utility and menu monotonicity imply

$$
y\leq Q_{S_k(h,X)}(l)
\leq v(q_B)
\leq v(m-k)<y.
$$

This is impossible.

The two comparisons are `Duel.compare_lower` and `Duel.compare_upper`.

### Why the two opposing increments must be related

Take $x<x'$ and $y<y'$ in $I$.

The next argument compares the change in $D$ over the $y$-interval with the length of the $x$-interval. It simultaneously compares the change in $E$ over the $x$-interval with the length of the $y$-interval.

The economic consequences of the two prohibited configurations are summarized below.

| Hypothetical behavior | Consequence at the constructed reports | Contradiction |
|---|---|---|
| Both opposing increments are too large | Both bidders must acquire all $m$ units | Feasibility |
| Both opposing increments are too small | Both bidders must miss their positive demands | Welfare approximation |

In each case, the strict inequalities leave enough room to perturb the intermediate heights and choose appropriate full-supply heights. The resulting step reports allow the comparisons (8) and (9) to be applied to both bidders at the same profile.

### Excluding simultaneous excessive increments

Suppose

$$
\begin{aligned}
D(y')-D(y)&>x'-x,\\
E(x')-E(x)&>y'-y.
\end{aligned}
\tag{10}
$$

The first strict inequality means that

$$
x'+D(y)<x+D(y').
$$

Consequently, one can lower $x$ slightly to some $r\in I$ with $r<x$ while preserving

$$
x'+D(y)<r+D(y').
$$

Apply the same reasoning to the second inequality to obtain $z\in I$ with $z<y$ and

$$
y'+E(x)<z+E(x').
$$

Then choose $X,Y$ satisfying

$$
\begin{aligned}
x'+D(y)&<X<r+D(y'),\\
y'+E(x)&<Y<z+E(x').
\end{aligned}
\tag{11}
$$

These choices define admissible step reports $S_k(r,X)$ and $S_l(z,Y)$, since $X>r$ and $Y>z$.

Indeed, the stronger lower bound from Section 4 implies

$$
x'+D(y)\geq H,\qquad
y'+E(x)\geq H.
$$

Thus the full-supply heights in this construction necessarily exceed $H$.

Consider the simultaneous step reports, writing

$$
a=S_k(r,X),\qquad b=S_l(z,Y).
$$

The upper bound on $Y$, through (6) with bidders exchanged, gives

$$
P_b(k)\leq x'.
$$

To apply (9), a strict inequality is needed. Because $x'\in I$ and the band is open, choose $h\in I$ satisfying

$$
x'<h.
$$

Then $P_b(k)<h$.

Furthermore, compatibility implies

$$
l\leq m-k<m.
$$

Consequently,

$$
b(l)=z\in I,\qquad
b(m-k)=z<y,
$$

and $b$ vanishes below $l$. All hypotheses of (9) now hold, giving

$$
P_b(m)\leq P_b(k)+D(y).
$$

The lower bound on $X$ implies

$$
X>x'+D(y)\geq P_b(k)+D(y)\geq P_b(m).
$$

Acquiring everything therefore gives positive utility. It also strictly dominates the intermediate option because

$$
\begin{aligned}
X-P_b(m)
&\geq X-P_b(k)-D(y)\\
&>x'-P_b(k)\\
&>r-P_b(k).
\end{aligned}
$$

Thus $A$ must receive all $m$ units.

For the other bidder, the upper bound $X<r+D(y')$ gives $Q_a(l)\leq y'$. Applying the symmetric upper comparison, using $a(m-l)=r<x$, yields

$$
Q_a(m)\leq Q_a(l)+E(x).
$$

Since $Y>y'+E(x)$ and $z<y'$, acquiring everything also gives $B$ strictly positive utility and strictly dominates its intermediate option.

Both bidders must therefore receive all $m$ units. This violates feasibility.

Hence (10) is impossible.

### Excluding simultaneous insufficient increments

Suppose instead

$$
\begin{aligned}
D(y')-D(y)&<x'-x,\\
E(x')-E(x)&<y'-y.
\end{aligned}
\tag{12}
$$

The first inequality implies

$$
x+D(y')<x'+D(y).
$$

Choose $x<r<x'$ sufficiently close to $x$ that

$$
r+D(y')<x'+D(y).
$$

Similarly, choose $y<z<y'$ sufficiently close to $y$ that

$$
z+E(x')<y'+E(x).
$$

Both $r$ and $z$ belong to $I$. Then choose $X,Y$ satisfying

$$
\begin{aligned}
r+D(y')&<X<x'+D(y),\\
z+E(x')&<Y<y'+E(x).
\end{aligned}
\tag{13}
$$

At the resulting step reports

$$
a=S_k(r,X),\qquad b=S_l(z,Y),
$$

the lower bound on $Y$, through (6) with bidders exchanged, implies

$$
P_b(k)\geq x'.
$$

Since $b(l)=z>y$, comparison (8) with $h=x'$ gives

$$
P_b(m)\geq x'+D(y).
$$

It follows that

$$
r<P_b(k),\qquad X<P_b(m).
$$

Every quantity giving $A$ positive value would yield strictly negative normalized utility. Bidder $A$ must therefore receive fewer than $k$ units.

Symmetrically, the lower bound on $X$ gives $Q_a(l)\geq y'$. Because $a(k)=r>x$, the opposing lower comparison gives

$$
Q_a(m)\geq y'+E(x).
$$

Thus

$$
z<Q_a(l),\qquad Y<Q_a(m),
$$

and $B$ receives fewer than $l$ units.

Realized welfare is zero, contradicting (3), since the two demands are compatible and their intermediate heights belong to $I$.

This contradiction remains valid when disposal is permitted. Even if some units are assigned, neither bidder obtains positive value.

*Declaration trace.* `Band.high_window`, `Band.low_window`, `Duel.high_full`, `Duel.low_miss`, `Duel.no_both_large` and `Duel.no_both_small`.

## 6. From finite subdivisions to linear prices

Write

$$
s=x'-x,\quad t=y'-y,\quad
e=E(x')-E(x),\quad d=D(y')-D(y).
$$

The conclusions of Section 5 exclude both of the following configurations,

$$
d>s\quad\text{and}\quad e>t,
$$

and

$$
d<s\quad\text{and}\quad e<t.
$$

These exclusions leave open the possibility that one increment is relatively large and the other relatively small.

The key feature is that the comparisons are crossed. The increment $d$ of $D$ is compared with the length $s$ of the interval on which $E$ is evaluated. Likewise, the increment $e$ of $E$ is compared with the length $t$ of the interval on which $D$ is evaluated.

The desired relation between the ordinary secant slopes is

$$
\frac{d}{t}\frac{e}{s}=1.
$$

Independent subdivision of the two intervals lets us adjust their relative lengths while preserving the total increments through telescoping. If the product of the slopes differs from one, suitable subdivision counts produce a pair of shorter intervals exhibiting one of the prohibited configurations.

### Strict monotonicity

First, the gap functions are strictly increasing within every band.

Suppose some increment of $D$ were nonpositive, so that for $y<y'$ in the band,

$$
D(y')-D(y)\leq0.
$$

Write $t=y'-y>0$. Choose a positive integer $N$ large enough that

$$
E(y')-E(y)<Nt.
$$

Subdivide $[y,y']$ into $N$ equal pieces. The increments of $E$ over these pieces telescope to $E(y')-E(y)$. Consequently, some piece $[u,v]$ satisfies

$$
E(v)-E(u)<t.
$$

At the same time,

$$
D(y')-D(y)\leq0<v-u.
$$

Pairing the $E$-interval $[u,v]$ with the original $D$-interval $[y,y']$ contradicts the exclusion of simultaneously insufficient increments.

Thus $D$ is strictly increasing within the band. Exchanging the bidders proves the same conclusion for $E$.

Hence $e,d>0$.

### The product identity

The stronger conclusion is

$$
\boxed{ed=st.}
\tag{14}
$$

Suppose first that $ed>st$. Since all four quantities are positive,

$$
\frac{s}{d}<\frac{e}{t}.
$$

Choose positive integers $M,N$ such that

$$
\frac{s}{d}<\frac{M}{N}<\frac{e}{t}.
$$

Such integers exist by the density of positive rationals. The supplied argument establishes the required integer inequalities directly by choosing a sufficiently large denominator.

Subdivide the $x$-interval into $M$ equal pieces and the $y$-interval into $N$ equal pieces. The inequalities imply

$$
\frac eM>\frac tN,
\qquad
\frac dN>\frac sM.
$$

Since the $E$-increments over the first subdivision sum to $e$, some piece has increment greater than $t/N$. Similarly, some $D$-piece has increment greater than $s/M$.

The selected $E$-piece has length $s/M$, and the selected $D$-piece has length $t/N$. Pairing them produces simultaneous excessive increments, contradicting Section 5.

Suppose instead that $ed<st$. Choose positive integers $M,N$ satisfying

$$
\frac e t<\frac M N<\frac s d.
$$

Then

$$
\frac eM<\frac tN,
\qquad
\frac dN<\frac sM.
$$

The same telescoping argument produces an $E$-piece with increment smaller than $t/N$ and a $D$-piece with increment smaller than $s/M$. Pairing these pieces contradicts the exclusion of simultaneous insufficient increments.

The two selected subintervals are independent. They may overlap, since the argument requires only that their endpoints belong to the common band.

Equation (14) follows without continuity, differentiability or any initial regularity assumption on the price functions.

### Affinity within a band

Rearranging (14) gives

$$
\frac{D(y')-D(y)}{y'-y}
=
\frac{x'-x}{E(x')-E(x)}.
$$

Fixing one $E$-interval shows that every secant slope of $D$ in the band is identical. Thus $D$ is affine there, with positive slope. Exchanging the bidders shows that $E$ is affine with the reciprocal slope.

### Extending the affine formulas globally

Fix $a>0$ and choose

$$
\delta=\frac{(2\alpha-1)a}{3}>0.
$$

For every $v\geq a$,

$$
v+2\delta<2\alpha v.
$$

Consequently, the three points

$$
v,\quad v+\delta,\quad v+2\delta
$$

fit inside a common band. To see this, choose a lower endpoint $L$ strictly between $(v+2\delta)/(2\alpha)$ and $v$, and then choose an upper endpoint $H$ strictly between $v+2\delta$ and $2\alpha L$.

Take the affine formula determined by $D(a)$ and $D(a+\delta)$. Affinity on a band containing $a,a+\delta,a+2\delta$ extends this formula over the entire interval $[a,a+2\delta]$.

The next interval,

$$
[a+\delta,a+3\delta],
$$

overlaps the first in an interval containing two distinct points. Its affine formula must therefore have the same slope and intercept.

Repeating the argument covers $[a,\infty)$. Different positive starting points produce overlapping tails, so their affine formulas also coincide.

Thus there exist $w>0$ and $b\in\mathbb R$ such that

$$
D(y)=wy+b
\qquad\text{for every }y>0.
$$

The bounds $0<D(y)\leq2y$ force $b=0$.

Indeed, if $b<0$, taking $y=-b/w>0$ would give $D(y)=0$. If $b>0$, taking $y=b/2$ would give

$$
D(y)=wy+b>b=2y.
$$

Both possibilities contradict (7).

Applying the same reasoning to the opposing gap and using (14), we obtain

$$
D(y)=wy,\qquad E(x)=w^{-1}x.
\tag{15}
$$

These formulas hold for all positive heights.

### Independence from the demand thresholds

Initially the coefficient $w$ could depend on the compatible pair $k,l$. Write

$$
w_{k,l}=P_{F_l(1)}(m)-P_{F_l(1)}(k).
$$

Let $\widetilde w_{l,k}$ denote the corresponding coefficient for bidder $B$. Equation (15) gives

$$
w_{k,l}\widetilde w_{l,k}=1.
$$

Increasing $k$ weakly decreases $w_{k,l}$, provided compatibility is preserved. This follows immediately from menu monotonicity, since the full-supply price is unchanged while the intermediate price weakly increases.

The effect of increasing $l$ requires a separate argument.

Suppose $l\leq l'$, both pairs $(k,l)$ and $(k,l')$ are compatible, and

$$
w_{k,l'}>w_{k,l}.
$$

Choose a band containing $1$. Positivity of the coefficients and openness of the band allow a height $y$ in that band satisfying

$$
1<y<\frac{w_{k,l'}}{w_{k,l}}.
$$

Then

$$
w_{k,l}y<w_{k,l'}.
$$

Choose $X$ such that

$$
1+w_{k,l}y<X<1+w_{k,l'}.
$$

Consider the single step report $a=S_k(1,X)$.

Against the flat demand $F_l(y)$, the first inequality and (6) imply

$$
Q_a(l)\geq y.
$$

Against the flat demand $F_{l'}(1)$, the second inequality and (6) imply

$$
Q_a(l')\leq1.
$$

Both conclusions concern the same menu $Q_a$. Together they give

$$
Q_a(l)\geq y>1\geq Q_a(l'),
$$

contradicting menu monotonicity because $l\leq l'$.

Hence increasing $l$ also weakly decreases the coefficient.

For every compatible pair, it follows that

$$
w_{k,l}\leq w_{1,1},
\qquad
\widetilde w_{l,k}\leq \widetilde w_{1,1}.
$$

All these coefficients are positive, and reciprocity gives

$$
w_{k,l}\widetilde w_{l,k}
=
w_{1,1}\widetilde w_{1,1}
=1.
$$

If either of the preceding inequalities were strict, the product on the left would be strictly smaller than the product on the right. Both inequalities must therefore hold with equality.

There is a **single positive weight** $w=w_{1,1}$, shared across all compatible demands of the given two-bidder rule, such that

$$
\boxed{
P_{F_l(y)}(m)-P_{F_l(y)}(k)=wy
}
\tag{16}
$$

for every compatible $k,l$ and every $y>0$.

The opposing weight is $1/w$.

The weight may depend on the underlying rule and the supply. In an economy with more than two bidders, different induced two-bidder rules may have different weights.

*Declaration trace.* `Band.large_piece`, `Band.large_subinterval`, `Band.small_subinterval`, `mesh_counts`, `Duel.gap_strict`, `Duel.gap_product`, `Band.span`, `Duel.line_extend`, `Duel.affine_tail`, `Duel.gap_linear`, `Duel.reciprocal`, `Duel.gap_second`, `Duel.gap_at_one_le`, `Duel.gap_at_one`, `Duel.weight_pos`, `Duel.weight_dual` and `Duel.common_gap`.

## 7. Constructing a simultaneous indifference profile

The next objective is to recover prices against suitably chosen nonflat valuations.

The common weight in (16) determines the additional price of acquiring everything against a flat opponent. By varying the flat report and observing which bidder receives the full supply, one can recover individual entries of the menu against a more general opponent.

### Recovering an interior price

Suppose every interior value $v(1),\ldots,v(m-1)$ belongs to a common band $I$.

Fix $0<k<m$, write $l=m-k$, and define the complementary cutoff

$$
c_k=w\bigl(v(m)-v(l)\bigr).
$$

Assume additionally that $c_k\in I$.

Test $A$'s menu against $v$ using $F_k(x)$, with $x\in I$.

If $B$ receives all units, its menu comparison with quantity $l$ gives

$$
v(m)-Q_{F_k(x)}(m)
\geq
v(l)-Q_{F_k(x)}(l).
$$

By (16) for the opposing bidder,

$$
Q_{F_k(x)}(m)-Q_{F_k(x)}(l)=\frac{x}{w}.
$$

Consequently,

$$
\frac{x}{w}\leq v(m)-v(l),
$$

or equivalently,

$$
x\leq c_k.
$$

Suppose instead that $B$ receives fewer than $m$ units.

Equation (3) forces $B$ to obtain positive value because $A$'s value is at most $x<H$. Write $q$ for $B$'s allocated quantity. Then $0<q<m$, so the interior hypothesis gives $v(q)<H$.

Equation (3) therefore also forces $A$ to obtain positive value. Its flat report implies that it receives at least $k$ units. Feasibility now gives

$$
0<q\leq m-k=l.
$$

Comparing $B$'s allocated quantity with acquiring everything yields

$$
v(m)-v(q)
\leq Q_{F_k(x)}(m)-Q_{F_k(x)}(q).
$$

The demands $q,k$ are compatible, so the common gap formula applies at the actual quantity $q$. Hence

$$
v(m)-v(q)\leq\frac{x}{w}.
$$

Monotonicity of $v$ gives

$$
v(m)-v(l)\leq v(m)-v(q)\leq\frac{x}{w},
$$

and therefore

$$
c_k\leq x.
$$

The two cases establish that a flat bidder wins its demand whenever $x>c_k$ and loses it whenever $x<c_k$, provided $x\in I$.

This determines the price exactly. If $P_v(k)>c_k$, choose $x\in I$ strictly between them. The bidder must win, contradicting $P_v(k)\leq x$. If $P_v(k)<c_k$, choose $x\in I$ strictly between these quantities. The bidder must lose, contradicting $x\leq P_v(k)$.

Thus

$$
\boxed{
P_v(k)=w\bigl(v(m)-v(m-k)\bigr).
}
\tag{17}
$$

No outcome at the cutoff itself has been prescribed.

### Recovering the full-supply price

Our argument for recovering the price at $m$ uses an additional hypothesis. The cutoff condition for one arbitrary interior quantity need not supply the corresponding condition at $m-1$.

Assume that

$$
w\bigl(v(m)-v(1)\bigr)\in I.
$$

Applying (17) at $k=m-1$ establishes both

$$
P_v(m-1)\in I
$$

and

$$
P_v(m-1)=w\bigl(v(m)-v(1)\bigr).
$$

Together with $v(1)\in I$, these are the price and valuation hypotheses used by `Duel.price_full`. They are sufficient for the following argument. No necessity claim is made.

For brevity, write

$$
p=P_v(m-1).
$$

Apply (8) with $k=m-1$, $l=1$, $h=p$, and any $y\in I$ satisfying $y<v(1)$. The common gap formula gives

$$
p+wy\leq P_v(m).
$$

Since $v(1)$ lies inside the open band, comparison heights can be chosen arbitrarily close to $v(1)$ from below. Thus

$$
p+wv(1)\leq P_v(m).
$$

More explicitly, if the inequality failed, one could choose $y\in I$ satisfying

$$
\frac{P_v(m)-p}{w}<y<v(1),
$$

contradicting the preceding lower bound.

For the reverse inequality, choose $h\in I$ with $p<h$. Such a choice is possible because $p\in I$.

Apply (9) with $k=m-1$, $l=1$, and any $y\in I$ satisfying $v(1)<y$. The remaining hypotheses hold because $v(0)=0$ and

$$
m-(m-1)=1.
$$

It follows that

$$
P_v(m)\leq p+wy.
$$

Choosing comparison heights arbitrarily close to $v(1)$ from above yields

$$
P_v(m)\leq p+wv(1).
$$

Again, a strict violation would allow a comparison height strictly between $v(1)$ and $(P_v(m)-p)/w$.

Combining the inequalities,

$$
\begin{aligned}
P_v(m)
&=p+wv(1)\\
&=w\bigl(v(m)-v(1)\bigr)+wv(1)\\
&=wv(m).
\end{aligned}
$$

Only the order properties of the real numbers and the openness of the band are needed for these comparisons. No continuity of the menu is assumed.

### Recovering an entire menu

The preceding arguments establish the following useful sufficient condition.

**Menu recovery.** Suppose $m\geq2$, every interior value of $v$ belongs to $I$, and every interior complementary cutoff satisfies

$$
w\bigl(v(m)-v(m-j)\bigr)\in I,
\qquad 0<j<m.
$$

Then, for every $0\leq j\leq m$,

$$
P_v(j)=w\bigl(v(m)-v(m-j)\bigr).
$$

The interior cases follow from (17). The hypothesis at $j=m-1$ supplies the conditions used for the full-supply price. The zero-price identity handles $j=0$.

Equivalently, suppose two admissible reports $u,v$ have all their interior values in the same band and satisfy

$$
u(j)=w\bigl(v(m)-v(m-j)\bigr)
$$

for every feasible quantity $j$. Then $P_v(j)=u(j)$ throughout the menu. This is the formulation used in `Duel.recover_menu`.

The resulting price formula has the economic interpretation of a weighted opportunity cost. Allocating $j$ units to $A$ leaves at most $m-j$ units for $B$, whose foregone value relative to receiving the entire supply is $v(m)-v(m-j)$.

The argument establishes this formula under the stated hypotheses. It does not characterize the complete menu against every admissible opposing valuation.

### Choosing complementary valuations

We now seek two valuations that coincide with their respective menus.

Three features are useful. Strictly positive interior slopes will permit changes to single coordinates while preserving monotonicity. Terminal jumps will enforce the complementary menu identities. Sufficiently small slopes will keep both sets of interior values inside a common band.

Choose a band $I=(L,H)$ containing $1$ and a sufficiently small $d>0$. Define

$$
\begin{aligned}
u(j)&=\mathbf 1_{\{j>0\}}+wdj+w\mathbf 1_{\{j=m\}},\\
v(j)&=\mathbf 1_{\{j>0\}}+dj+w^{-1}\mathbf 1_{\{j=m\}},
\end{aligned}
\tag{18}
$$

for $0\leq j\leq m$.

Choose $d$ so that

$$
dm<H-1,\qquad wdm<H-1.
$$

For example, any $d$ satisfying

$$
0<d<
\min\left\{
\frac{H-1}{m},
\frac{H-1}{wm}
\right\}
$$

will do.

Both valuations are normalized and strictly increasing on the feasible quantities. Their interior values belong to $I$, since for $0<j<m$,

$$
u(j)=1+wdj,\qquad v(j)=1+dj.
$$

For an interior quantity $j$, direct substitution gives

$$
\begin{aligned}
w\bigl(v(m)-v(m-j)\bigr)
&=w\left[
1+dm+w^{-1}-(1+d(m-j))
\right]\\
&=1+wdj\\
&=u(j).
\end{aligned}
$$

At $j=0$, both sides vanish. At $j=m$,

$$
wv(m)=w+wdm+1=u(m).
$$

The symmetric calculation establishes that, for every $0\leq j\leq m$,

$$
\begin{aligned}
u(j)&=w\bigl(v(m)-v(m-j)\bigr),\\
v(j)&=w^{-1}\bigl(u(m)-u(m-j)\bigr).
\end{aligned}
$$

In particular, every interior complementary cutoff for either bidder belongs to the common band, including the cutoff used to recover the full-supply price.

Applying menu recovery in both directions establishes

$$
\boxed{
P_v(j)=u(j),\qquad Q_u(j)=v(j)
\quad\text{for every }0\leq j\leq m.
}
\tag{19}
$$

At this one profile, every quantity gives each of the two bidders the same normalized menu utility of zero. No particular tie-breaking convention has been assumed.

*Declaration trace.* `Band.Interior`, `Duel.other_menu`, `Duel.opponent_full`, `Duel.opponent_split`, `Duel.price_inside`, `Duel.price_full`, `Duel.recover_menu`, `rampValue`, `ramp`, `ramp_strict`, `ramp_band`, `ramp_dual` and `Duel.tie_profile`.

## 8. Every positive coordinate is essential

Fix the profile $(u,v)$ from (19), and let $q_A$ be $A$'s allocated quantity.

Consider any positive coordinate $j\leq m$.

### Changing an allocated coordinate

If $j=q_A$, lower $u(j)$ to $u(j-1)$, leaving every other feasible entry unchanged.

The resulting valuation remains normalized and nondecreasing. Since $u$ is strictly increasing, its new value at $j$ is strictly below the unchanged menu price,

$$
u(j-1)<u(j)=P_v(j).
$$

Quantity $j$ now gives strictly negative normalized utility, while quantity zero gives zero. Truthfulness precludes retaining the original allocation.

### Changing an unallocated coordinate

If $j\neq q_A$, raise $u(j)$ to

$$
\begin{cases}
u(j+1),&j<m,\\
u(m)+1,&j=m.
\end{cases}
$$

This modification also preserves admissibility.

At the unchanged opposing menu, quantity $j$ now gives strictly positive normalized utility. The original quantity still gives zero because its valuation entry has not changed.

Again the allocation must change.

The same construction applies to every coordinate of $B$.

When the modified coordinate is $m$, the formal report is extended constantly beyond $m$ using its new terminal value. Among the feasible quantities, only the selected coordinate changes.

Crucially, all $2m$ deviations start from the **same original profile**. This is stronger than establishing that each coordinate matters somewhere. Every one of the positive coordinates is individually essential to the allocation at one common input.

### The case of one unit

When $m=1$, use the profile in which both bidders value the single unit at one.

The welfare guarantee forces the mechanism to allocate the unit to one of them.

If a bidder wins at this profile, changing its value to zero forces the other bidder to win. Allocating the unit to the zero-valued bidder or leaving it unassigned would violate the positive welfare guarantee.

If a bidder loses, changing its value to three forces it to win, since

$$
3\alpha>1.
$$

Each bidder therefore has a single-coordinate deviation that changes its allocation. This argument establishes sensitivity without making any claim about simultaneous indifference at the original profile.

Combining the two supply cases, for every positive $m$ the two-bidder rule has reports $u,v$ such that every positive coordinate of $u$ is individually essential to $A$'s quantity and every positive coordinate of $v$ is individually essential to $B$'s quantity.

*Declaration trace.* `Report.StrictOnSupply`, `Report.single_entry`, `Rule.Sensitive`, `Duel.sensitive_of_menu`, `Duel.one_sensitive` and `Duel.sensitive_pair`.

### Example

Take $m=3$, $\alpha=0.6$, $w=1$, and $d=0.02$. The band

$$
I=(0.95,1.10)
$$

satisfies (2), since

$$
1.10<2(0.6)(0.95)=1.14.
$$

Both small-slope conditions hold because

$$
dm=wdm=0.06<0.10.
$$

The construction gives identical valuations and normalized menus.

| Quantity | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $u(j)=v(j)$ | 0 | 1.02 | 1.04 | 2.06 |
| Normalized price | 0 | 1.02 | 1.04 | 2.06 |
| Normalized utility | 0 | 0 | 0 | 0 |

Suppose the mechanism assigns one unit to $A$ and two to $B$.

Raising $A$'s value for two units from $1.04$ to $2.06$ makes that option strictly preferable. Its normalized utility becomes

$$
2.06-1.04=1.02,
$$

while the original allocation still gives zero.

Alternatively, lowering $A$'s value for one unit to zero makes the assigned quantity strictly undesirable, with normalized utility

$$
0-1.02=-1.02.
$$

Analogous changes work at every other positive coordinate. All six positive-quantity queries are therefore necessary on this profile for a mechanism satisfying the hypotheses with this weight.

This is a numerical illustration of the analytical construction. No simulation is required.

## 9. From sensitivity to the query lower bound

### Deterministic replay

Consider a deterministic execution at the constructed profile. If a query $(i,j)$ never occurs, changing only that coordinate leaves every observed answer unchanged.

Induction on the execution shows that the mechanism asks the same subsequent questions and terminates with the same outcome.

At the initial history, the plan chooses the same action on both inputs. Whenever it asks a question from the original execution, the answer is unchanged, so the next history is also identical. Eventually the plan reaches the same terminal history and returns the same allocation and payments.

More formally, if profiles $v,w$ satisfy

$$
\operatorname{reply}(v,q)=\operatorname{reply}(w,q)
$$

for every question $q$ occurring in the original trace $\operatorname{trace}_M(v)$, then

$$
\operatorname{out}_M(v)=\operatorname{out}_M(w).
$$

Agreement on the original trace suffices because that trace can be replayed on the modified input, and determinism gives uniqueness of the outcome.

But sensitivity supplies a change at precisely the omitted coordinate that forces a different allocated quantity.

Every positive coordinate must therefore appear in the original execution.

This reasoning is captured by `Executes.replay`, `Executes.unique`, `Mechanism.same_outcome` and `Mechanism.queried_of_change`.

### Restriction to an arbitrary pair

For $n\geq2$, choose any two distinct bidders $i,j$. Fix every other bidder's report at the zero valuation.

Given reports $a,b$ for the designated pair, apply the original mechanism to the resulting full profile. Retain the quantities and payments of $i,j$ to obtain a two-bidder rule.

This induced rule inherits all three economic properties required by the preceding argument.

- **Truthfulness.** A unilateral deviation by either designated bidder is a unilateral deviation in the original mechanism, with all other reports fixed.
- **Feasibility.** The sum of the designated bidders' quantities cannot exceed the total allocated quantity, which is at most $m$.
- **Welfare approximation.** Every feasible allocation to the designated pair extends to a feasible allocation of the original economy by assigning zero units to the remaining bidders. Those bidders contribute zero welfare under both the benchmark and the mechanism's actual allocation, even if they receive units.

The induced two-bidder rule therefore has a profile $(a,b)$ at which every positive coordinate of both reports is individually essential.

Embed this profile back into the original economy, keeping every other report at zero. Each single-coordinate deviation of the induced rule corresponds to a single-coordinate deviation of the original mechanism.

Deterministic replay now implies that the original execution queries every positive coordinate of both designated bidders.

Formally, if $\operatorname{trace}_M(v)$ denotes the list of questions asked by mechanism $M$ on profile $v$, the stronger conclusion is

$$
\boxed{
\begin{gathered}
\forall i\neq j,\ \exists v,\ 
\forall r\in\{1,\ldots,m\},\\
(i,r)\in\operatorname{trace}_M(v)
\quad\text{and}\quad
(j,r)\in\operatorname{trace}_M(v).
\end{gathered}
}
$$

The profile is chosen after the pair. The argument establishes no requirement that a common profile work for every pair simultaneously.

### Counting the questions

There are $m$ positive-quantity questions for each designated bidder. The two question sets are disjoint because the bidders are distinct.

Their union therefore contains $2m$ distinct questions, all of which appear in the original execution. Repeated questions and queries at quantity zero can only increase the execution length.

Consequently, for every $n\geq2$ and $m\geq1$,

$$
\boxed{
\exists v,\qquad
\#\mathrm{queries}_M(v)\geq2m.
}
$$

This is the existential formulation of `Mechanism.query_lower_bound`.

If worst-case complexity is defined by taking a supremum, the appropriate codomain is the extended natural numbers,

$$
Q_M=
\sup_{v\in\operatorname{Profile}(n,m)}
\#\mathrm{queries}_M(v)
\in\mathbb N\cup\{\infty\}.
$$

With this convention, the equivalent worst-case statement is

$$
Q_M\geq2m.
$$

The extended codomain matters because finite termination on each input does not imply a uniform finite bound over all inputs. For example, a mechanism could elicit all valuations, compute an efficient truthful outcome, and then repeat a redundant query $\lceil v_1(m)\rceil$ times before returning that outcome. Every execution would terminate, while the execution lengths would be unbounded at fixed $n,m$.

The existential formulation avoids any need to assume a finite worst-case running length.

*Declaration trace.* `pairProfile`, `pairQty`, `pairQty_sum`, `pair_le_sum`, `pair_welfare`, `Mechanism.inducedDuel`, `Mechanism.queries_pair`, `count_pair` and `Mechanism.query_lower_bound`.

### Separation from polynomial query complexity

Finally, suppose there existed a fixed approximation factor $\alpha>1/2$, a constant $C>0$, and a natural number $d$ such that for every positive bidder count and supply, some feasible truthful mechanism guaranteed the approximation factor using at most

$$
C\bigl(n+1+\log(m+1)\bigr)^d
$$

queries on every admissible profile.

This formulation permits a separately designed mechanism for each public pair $(n,m)$. The constants $\alpha,C,d$ are uniform across all such pairs.

Set $n=2$ and $m=2^r-1$, with $r\geq1$. The proposed upper bound becomes

$$
C(3+r\log2)^d,
$$

whereas the lower bound becomes

$$
2(2^r-1).
$$

For $r\geq1$,

$$
3+r\log2\leq(3+\log2)r.
$$

Hence the proposed upper bound is at most

$$
C(3+\log2)^d r^d.
$$

Exponential growth eventually exceeds this fixed polynomial. In particular, one can choose $r\geq1$ such that

$$
C(3+\log2)^d r^d<2^r.
$$

For completeness, an elementary argument establishes the required exponential separation. Given a constant $A>0$ and degree $d$, choose a natural number $N$ with $A<2^N$. Set

$$
s=2d+N,\qquad r=2^{2s}.
$$

The elementary inequality $s+1\leq2^s$ implies

$$
N+2sd\leq s+s^2\leq (s+1)^2\leq2^{2s}=r.
$$

Therefore

$$
Ar^d
<
2^N(2^{2s})^d
=
2^{N+2sd}
\leq2^r.
$$

Taking $A=C(3+\log2)^d$ gives the desired choice of $r$.

Since $2^r\leq2(2^r-1)$ for $r\geq1$, we obtain

$$
C(3+r\log2)^d<2(2^r-1),
$$

contradicting the query lower bound.

Every fixed polynomial in $n$ and $\log(m+1)$ admits an upper envelope of the displayed form on the relevant domain. The choice of a fixed logarithm base greater than one affects only constant factors. The Lean formulation uses the natural logarithm.

Thus no uniform polynomial-query family can satisfy the required welfare guarantee.

In the notation of the supplied formalization, the final conclusion is

$$
\begin{aligned}
\neg\exists\;&\alpha,C\in\mathbb R,\ d\in\mathbb N,\\
&\alpha>\tfrac12\ \land\ C>0\\
&{}\land\ \forall n,m\geq1,\ \exists M,\quad
M\text{ is feasible, truthful and guarantees }\alpha,\\
&\hspace{40mm}\land\ 
\forall v,\ 
\#\mathrm{queries}_M(v)
\leq C\bigl(n+1+\log(m+1)\bigr)^d.
\end{aligned}
$$

This completes the impossibility argument expressed in `query_separation` and `resolution`.

## 10. Scope, attribution and limitations

The result applies to deterministic direct mechanisms with arbitrary normalized monotone real valuations, unrestricted real payments, possible disposal, and worst-case adaptive value-query complexity. No scalability, fixed-range or diminishing-returns assumption is imposed.

The mechanism may be designed separately for each public pair $(n,m)$. Only the approximation factor and polynomial query envelope must be uniform.

Several boundaries deserve emphasis.

- **The approximation threshold is strict.** At exactly one half, the band construction fails because no positive $L<H$ can satisfy $H<2\alpha L$. The theorem establishes no impossibility at that boundary.
- **The meaningful approximation range is $1/2<\alpha\leq1$.** For $\alpha>1$, feasibility already precludes the guarantee on profiles with positive optimal welfare.
- **The bidder count matters.** The lower bound requires at least two bidders. A single bidder can receive the entire supply at zero payment without any queries. Fixing $n=2$ nevertheless suffices to rule out a uniform polynomial family covering every positive bidder count.
- **Randomization is outside the model.** The deterministic indistinguishability argument does not directly settle randomized mechanisms or expected welfare guarantees.
- **The valuation domain matters.** The proof uses unrestricted monotone valuations, including threshold demands, step valuations with potentially large jumps and valuations with increasing marginal values. Restricted domains such as diminishing marginal valuations require separate analysis.
- **The information model matters.** The conclusion concerns individual value queries. Demand queries and other richer elicitation interfaces provide different information.
- **The general lower bound is $2m$.** For more than two bidders, the proof establishes complete elicitation of any designated pair on a suitable profile. It does not establish an $nm$ lower bound on a single profile.

The distinction concerning the valuation domain is particularly important. The final simultaneous-indifference witness need not exhibit strict superadditivity across complementary quantities. For example, when $w=1$, the valuations in (18) satisfy

$$
u(m)=u(j)+u(m-j)
\qquad(0<j<m).
$$

When $m=2$ and $w=1$, the constructed valuation is even linear on the feasible quantities. The role of the unrestricted domain extends throughout the proof, especially through the threshold and step reports used to derive the menu restrictions.

### Tightness for two bidders

For $1/2<\alpha\leq1$, the assumptions are jointly satisfiable.

Consider complete elicitation followed by welfare maximization with deterministic tie-breaking and Vickrey–Clarke–Groves payments.

For two bidders, elicit all $2m$ positive-quantity values. The zero-quantity values are known by normalization. Choose a feasible allocation $(q_A,q_B)$ maximizing

$$
a(q_A)+b(q_B).
$$

Use the payments

$$
\boxed{
p_A=b(m)-b(q_B),\qquad
p_B=a(m)-a(q_A).
}
$$

These are the externalities imposed on the opposing bidders. Without $A$, bidder $B$ could receive the full supply and obtain value $b(m)$. With $A$ present, bidder $B$ receives value $b(q_B)$. The payment for $B$ has the symmetric interpretation.

To verify truthfulness, fix $B$'s report $b$ and let $a$ be $A$'s true valuation. At the allocation selected under truthful reporting, $A$'s utility is

$$
\begin{aligned}
a(q_A)-p_A
&=a(q_A)-\bigl(b(m)-b(q_B)\bigr)\\
&=a(q_A)+b(q_B)-b(m).
\end{aligned}
$$

The final term is independent of $A$'s report. Truthful reporting selects an allocation maximizing the remaining expression over all feasible allocations.

Any alternative report can induce only another feasible allocation, so no deviation can increase $A$'s true utility. The same reasoning applies to $B$.

The mechanism is therefore dominant-strategy truthful and achieves optimal welfare. Both the allocation and the payments can be computed from the initial $2m$ answers.

This example also connects the upper bound with the opportunity-cost interpretation of Section 7. With efficient allocation and the usual full-allocation convention, the normalized prices correspond to the opposing bidder's foregone value, with weight $w=1$.

Consequently, for two bidders and every $1/2<\alpha\leq1$, the minimum achievable worst-case value-query complexity is exactly

$$
\boxed{2m.}
$$

This upper-bound construction and its truthfulness proof are external to the supplied Lean formalization.

### Interpretation of the source question

The working formulation asks whether a deterministic DSIC auction can guarantee a fixed welfare fraction strictly above one half using polynomially many value queries in $n$ and $\log m$.

The pilot resolves several potentially consequential ambiguities.

- The approximation factor is a fixed constant shared across all positive bidder counts and supplies.
- The query bound is a worst-case bound over every admissible profile.
- Allocation and payment computation must be supported by the same value-query execution.
- Units may remain unassigned.
- The mechanism may depend on the public parameters $n,m$.
- Computational operations between queries are unrestricted.
- The polynomial bound uses $\log(m+1)$, which includes the single-unit case without difficulty.

Under these conventions, the answer is negative.

Allowing richer queries, randomization or a restricted valuation domain would change the mathematical question. Changing the uniformity requirements could also change the asymptotic formulation.

The underlying $2m$ theorem is stronger in one respect than the stated uniform impossibility. For every fixed $n\geq2$ and $m\geq1$, it applies to every $\alpha>1/2$. Thus even a welfare fraction that depends on $n,m$ and approaches one half from above remains subject to the same pointwise lower bound whenever it is strictly greater than one half.

### Attribution and verification status

[Noam Nisan’s EconCS-Bench formulation](https://github.com/aieconcs/econcs-bench/blob/f7ce5437e562a0f14642c33f0bce2eb76d79c585/multi-unit-dsic/PROBLEM.md)

[Dobzinski and Nisan](https://www.cs.cmu.edu/~sandholm/cs15-892F15/MechanismsMulti-UnitAuctionsEC07.pdf) established the half guarantee and a maximal-in-range lower bound. Their [Beyond Roberts’ Theorem](https://arxiv.org/abs/1004.1449) developed related menu arguments and a lower bound for scalable mechanisms. [Lavi, Mu’alem and Nisan](https://www.eecs.harvard.edu/cs286r/courses/spring07/Mualem04.pdf) treated full allocation. This lower bound permits disposal and assumes neither scalability nor a fixed range. The half-guarantee construction follows Dobzinski and Nisan’s grid method. [Dobzinski’s Theorem B.2](https://arxiv.org/pdf/1604.01971) already uses the single-menu perturbation argument. Here both bidders are simultaneously indifferent across quantities, making every positive coordinate essential on one profile. No claim of priority is made.

Harbor checked the Lean proof. An [independent offline replay](traces/replay.txt) confirmed that `resolution` uses only propext, Classical.choice and Quot.sound. Human review pending.

### Conclusion

The mathematical conclusion within the specified pilot model is precise.

**For every $n\geq2$ and $m\geq1$, a deterministic, feasible, dominant-strategy truthful auction guaranteeing strictly more than half of optimal welfare must, in the worst case, elicit every positive-quantity value of two bidders. For every designated pair, there is a profile at which all $2m$ of those values are individually indispensable.**

For two bidders, complete elicitation with efficient allocation and truthful payments attains this bound exactly.

Consequently, no such auction family can have worst-case value-query complexity polynomial in the number of bidders and the logarithm of supply.