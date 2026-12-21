# Unanimity can be arbitrarily misleading in Bayesian social learning

*Research note · FE-178*

### Setting and problem

Consider a finite undirected social network. Nature selects a state $\theta\in\{R,B\}$ with equal probabilities. Each agent receives a conditionally independent private signal matching the state with probability $p>1/2$. Agents act sequentially in a uniformly random order, observing their own signal and the identities and decisions of earlier neighbors. Arrival times and the ordering of observed decisions remain hidden. Each agent maximizes her probability of choosing the correct state.

Fix a group $U$ before play and let $E_U$ denote unanimous red decisions among its members. The question, attributed to Itai Arieli, Fedor Sandomirskiy and Rann Smorodinsky, is whether unanimity in a color-symmetric Bayesian Nash equilibrium guarantees

$$
\Pr(\theta=R\mid E_U)\ge p.
$$

### Exact result

**The universal inequality holds if and only if signals are perfect.** For every fixed $p\in(1/2,1)$ and every $\varepsilon>0$, sufficiently large networks in an explicit sequence satisfy, at every Bayesian Nash equilibrium,

$$
\Pr(E_U)>0,\qquad
\Pr(\theta=R\mid E_U)<\varepsilon,\qquad
\max_{i\in U}\Pr(a_i\ne\theta)<\varepsilon.
$$

Each network admits a jointly color-symmetric equilibrium. The selected voters are pairwise nonadjacent and equivalent under graph automorphisms preserving their group.

### The crux

Individual accuracy places surprisingly little restriction on the relative likelihoods of extreme collective outcomes. Write $q=1-p$ and define

$$
A=\Pr(E_U\mid R),\qquad B=\Pr(E_U\mid B).
$$

Bayes’ rule gives

$$
\Pr(R\mid E_U)=\frac{A}{A+B}.
$$

The proposed inequality is equivalent to $qA\ge pB$. The construction instead makes $A/B\to0$. A rare common mistake coordinates the entire electorate, while numerous local opportunities for disagreement make correct unanimity even rarer.

### Construction and proof strategy

The network contains $n^{16}$ blocks of $n^5$ voters each. Every block has a shared center. Each voter has a private guide, $n^{12}$ relays and a clique of $6n^{24}$ peers. A global hub connects to every relay and peer. The hub, centers and guides respectively possess $n^{320},n^{18},n^{19}$ private leaves.

A leaf acting before its parent reveals its signal. With $\rho=\frac12+2pq<1$, a majority comparison bounds the error given $j$ earlier leaves by $\rho^j$ for that comparison strategy. Averaging over the uniformly distributed number of earlier leaves and invoking equilibrium optimality gives a parent with $D$ leaves the error bound

$$
\frac1{D+1}\sum_{j=0}^{D}\rho^j
\le\frac1{(1-\rho)(D+1)}.
$$

**Mistaken unanimity.** In state blue, the hub arrives first and receives a red signal with probability $q/|V|$. Its ordinarily exceptional reliability induces reporters to propagate red. Bayesian likelihood comparisons and bounds on exceptional observations establish that all voters follow with conditional probability at least one-half. Hence

$$
B\ge\frac{q}{2|V|}.
$$

**Correct unanimity.** In state red, fix either hub announcement and its relative arrival position within a block. Two mechanisms can produce dissent. An early voter may encounter a mistakenly unanimous peer clique, whose error probability remains at least $q^2$ along the relevant unanimous prefix. Alternatively, a highly reliable guide acting before its leaves may mistakenly recommend blue and decisively outweigh otherwise unanimous red reports.

After accounting for exceptional observations, each block has dissent probability at least $n^{-15}$, uniformly over hub positions. Successively removing blocks using this uniform conditional bound and summing over both hub announcements yields

$$
A\le2(1-n^{-15})^{n^{16}}\le2e^{-n}.
$$

Since $|V|\le n^{321}$,

$$
\Pr(R\mid E_U)\le\frac AB
\le\frac4q n^{321}e^{-n}\longrightarrow0.
$$

Meanwhile, comparison with strategies aggregating relay reports bounds individual voter error by $O_p(n^{-6})$.

### Scope

The electorate grows along the sequence, and unanimity becomes exceptionally rare. The result concerns a particular posterior in the hidden-order model. It establishes that **almost perfectly accurate rational voters can collectively deliver an almost certainly incorrect unanimous recommendation.**