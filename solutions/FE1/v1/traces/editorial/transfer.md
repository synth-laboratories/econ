# Rational dilution already suffices

Yes. Blackwell monotonicity extends the rational dilution axiom to every real observation probability in $[0,1]$, so the characterization and uniform continuity conclusion apply unchanged.

Fix an experiment $X$ on an arbitrary measurable space $(S,\mathcal F)$. Use the disjoint union $S_*=S\sqcup\{*\}$ with the sigma algebra consisting of $A$ and $A\cup\{*\}$ for $A\in\mathcal F$. Write $X_s$ for the dilution of $X$ at probability $s\in[0,1]$. Its state-$i$ law on this space is

$$\nu_i^s=s\mu_i^X+(1-s)\delta_*.$$

All such dilutions are admissible. For $0<s<1$, the likelihood ratio on the original signal branch is the original ratio and is one at $*$, so positive-order absolute mixed moments of the likelihood logs are scaled by $s$. Mutual absolute continuity is preserved. At $s=0$ the experiment observes only the common atom and all likelihood logs are zero almost surely. At $s=1$ the measures recover $X$ under its inclusion into the disjoint union, and the extra atom has zero mass in every state.

If $0\le p\le r\le1$ and $r>0$, define a state-independent Markov kernel on $S_*$ by

$$K(x,B)=\begin{cases}
\dfrac{p}{r}\mathbf1_B(x)+\left(1-\dfrac{p}{r}\right)\mathbf1_B(*),&x\in S,\\
\mathbf1_B(*),&x=*.
\end{cases}$$

For each $x$, this is a probability measure in $B$, and for each measurable $B$, the right side is a measurable function of $x$. This uses only the sigma algebra itself, requiring no topology, regular conditional probabilities or standard Borel assumption. The kernel independently erases a previously observed signal with probability $1-p/r$ and otherwise passes it on. An originally null report stays null. Direct integration for every state $i$ gives

$$\int K(x,B)\,d\nu_i^r(x)=p\mu_i^X(B\cap S)+(1-p)\mathbf1_B(*)=\nu_i^p(B).$$

Hence $X_r$ Blackwell dominates $X_p$, implying $C(X_p)\le C(X_r)$. When $r=0$ we necessarily have $p=0$ and equality follows using the identity kernel. The same formula handles $p=0<r$ by erasing all observations and handles $r=1$ by independently erasing the original experiment's observations. At equal positive probabilities it simply passes observations through.

By hypothesis $C(X_q)=qC(X)$ for every rational $q\in[0,1]$, including both endpoints. For any $p\in(0,1)$ choose rationals $q_n\le p\le r_n$ with $q_n,r_n\to p$. The comparison just proved gives

$$q_n C(X)\le C(X_p)\le r_n C(X).$$

The cost $C(X)$ is a finite real number. The two bounds converge to the same value $pC(X)$ by ordinary real arithmetic, hence $C(X_p)=pC(X)$. This argument includes zero-cost experiments. It never assumes any continuity of the cost as experiments vary, even along dilution probabilities. It is a squeeze using monotonicity and rational density. The map on probabilities is now known to be linear, and any resulting continuity of that map is a consequence.

The full three axioms and full moment domain therefore hold. Applying the theorem yields fixed nonnegative directed KL coefficients $\beta_{ik}$. For $N\ge1$, the first raw moments that equal the directed divergences are among the quantities bounded by $d_N$. Consequently

$$|C(X)-C(Y)|\le\left(\sum_{i\ne k}\beta_{ik}\right)d_N(X,Y).$$

Uniform continuity on the entire experiment domain follows with $N=1$. The extension from rational dilution uses no assumption about the continuity of cost. The only limit at that step concerns real numbers multiplying a fixed finite cost, and the characterization supplies the desired continuity in the experiment distance.
