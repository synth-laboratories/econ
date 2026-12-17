An economist observes the distribution of menus and the unconditional choice shares of alternatives, but does not observe which choices came from which menus. Menus and strict preference rankings are drawn independently, and consumers choose their most preferred available alternative. Suppose some distribution of rankings rationalizes these marginals. Can the economist always find a common linear axis on which all consumers’ preferences are single-peaked, given complete freedom to choose the axis after seeing the data?

The Lean theorem `resolution` establishes that the answer is **no**. Its formal witness has four alternatives $X=\{a,b,c,d\}$, each of the 15 nonempty menus equally likely, and choice shares

$$
\lambda(a)=\frac8{15},\qquad
\lambda(b)=\lambda(c)=\lambda(d)=\frac7{45}.
$$

To see why these data are consistent, consider a fixed ranking. An alternative is chosen whenever the menu includes it, excludes everything ranked above it, and includes any subset of alternatives ranked below it. The formal proof verifies this counting argument through a bijection. From best to worst, the four positions yield choice probabilities

$$
\frac8{15},\quad\frac4{15},\quad\frac2{15},\quad\frac1{15}.
$$

The distribution `topLaw` assigns equal weight to the six rankings placing $a$ first. Symmetry among the remaining alternatives delivers exactly the stated shares.

**The decisive restriction is that choice shares can reveal adjacency.** If $i$ and $k$ are nonadjacent on a common axis, some alternative lies between them. Single-peakedness requires that intermediate alternative to outrank at least one endpoint. Hence the endpoints cannot occupy the two best positions together. Their combined choice probability is at most

$$
\lambda(i)+\lambda(k)\leq\frac8{15}+\frac2{15}=\frac23.
$$

Averaging preserves this bound. Yet for every $x\ne a$,

$$
\lambda(a)+\lambda(x)=\frac{31}{45}>\frac23.
$$

Every admissible axis would therefore have to give $a$ three immediate neighbors. A linear axis permits at most two. This rules out every axis and every alternative rationalizing distribution.

The rejection survives mixing `topLaw` with a uniform distribution over all 24 rankings. For any mixing weight $0<\varepsilon<2/17$, every ranking receives positive probability, while each offending pair still exceeds the bound by $(2-17\varepsilon)/90$.

Thus an unknown common axis has testable implications even with marginal data alone. The result assumes strict rankings and independent draws. It establishes neither that four alternatives are necessary nor a general characterization of rationalizable marginals. The perturbation bound is sufficient, with no claim of sharpness.