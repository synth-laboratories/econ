# FE-249 · Two messages per receiver under signal leakage

## Setting and result

An informed sender commits to a joint distribution of private messages in each state $\theta\in\{0,1\}$, where $\Pr(\theta=1)=\lambda$. Each receiver observes its own message and the original messages of its incoming neighbors in an independently drawn leakage graph. Receiver $i$ adopts whenever its posterior probability of state zero is at most $p_i\le1-\lambda$.

The sender earns a monotone payoff $V(S)$ from the adopter set $S$, with $V(\varnothing)=0$. Let $U_b$ denote the supremum of expected payoff using at most $b$ original letters per receiver, and $U_*$ the unrestricted finite-alphabet benchmark.

**There is no universal constant $c>0$ guaranteeing $U_2\ge cU_*$.** For every real $a\ge1$ and integer $d\ge3a$, a finite instance satisfies

$$
\boxed{U_3=U_*=1,\qquad U_2\le\frac7{a+1}.}
$$

The crux is that leakage makes relationships between messages economically valuable. Three letters can coordinate persuasive evidence across many receivers. Binary letters force repetitions that exhaust the available favorable-state probability mass.

## Constructing the economy

Set $\lambda=1/(a+1)$ and every threshold to $1/2$. Writing $L_\theta(C)$ for the conditional probability of observation $C$ in state $\theta$, Bayes’ rule reduces adoption to

$$
aL_0(C)\le L_1(C).
$$

Create one auxiliary receiver per vertex $v\in\{0,1,2\}^d$. For each direction $j$, define $T_jv$ by preserving coordinate $j$ and incrementing every other coordinate modulo three. Each $T_j$ partitions the grid into triangles because $T_j^3v=v$.

Create a target receiver $(j,v)$ for every direction and vertex. Through deterministic leakage, each target observes all target messages and the auxiliary messages at $v,T_jv$. The sender earns one exactly when every target in some direction adopts.

## Why three letters suffice

Send constant messages to targets. In state zero, draw a uniform direction $K$ and send each auxiliary $v$ its coordinate $v_K$. In state one, send all auxiliaries the same uniformly drawn ternary letter.

For target $(j,v)$, an agreeing pair $(c,c)$ occurs in state zero only if $K=j$. Consequently,

$$
aL_0(c,c)\le\frac ad\le\frac13=L_1(c,c).
$$

Agreement induces adoption. Every target in direction $K$ adopts in state zero, while all targets adopt in state one. The sender therefore earns one surely.

## Why two letters fail

Fix a complete target-message tuple. Let $q>0$ be its successful low-state probability mass and $H$ its total high-state mass. Draw $X,Y$ independently from the normalized successful low-state distribution for this tuple.

At each auxiliary vertex, binary messages match across the draws with probability

$$
p^2+(1-p)^2\ge\tfrac12.
$$

Fix $X=x$ and select one of its winning directions. For any edge in that direction, matching both endpoints reproduces an adopting target’s complete observation. The posterior inequality therefore bounds the probability of this double match by $H/(aq)$.

On each triangle, the three match indicators satisfy

$$
P+Q+R\le1+PQ+QR+RP.
$$

Averaging over triangles and draws bounds the expected matching fraction from both sides:

$$
\frac12\le\frac13+\frac{H}{aq},
\qquad\text{hence}\qquad aq\le6H.
$$

Summing over target tuples gives $a\Pr_0(\mathrm{win})\le6$. Thus

$$
U_2\le\frac{a\Pr_0(\mathrm{win})+1}{a+1}
\le\frac7{a+1}\longrightarrow0.
$$

## Scope

A refinement retaining actual high-state matching probabilities improves the bound to $5/(a+1)$. Separately, every $n$-receiver instance satisfies $U_2\ge\max\{\lambda,1/n\}U_*$. Hence a vanishing ratio requires both a shrinking favorable-state prior and a growing population.

The separation concerns original message alphabets and permits arbitrary correlation. Three letters attain optimality in this family. Their universal sufficiency remains unresolved by the construction.

## Prior work

[Nika Haghtalab, Mingda Qiao and Kunhe Yang](https://arxiv.org/pdf/2411.16624v2#page=21) asked whether two messages per receiver can approximate the best expected payoff under leakage. Their Appendix E.2 gives computational evidence of a strict gap on three receivers and uses equality relations between messages. This family rules out every positive constant approximation. Receivers respond to their observations, with no requirement that messages be obeyed as recommendations. The result concerns expected utility for a general nondecreasing set payoff.
