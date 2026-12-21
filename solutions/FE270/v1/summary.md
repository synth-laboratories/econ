# FE-270 · The limits of pure action recommendations in cheap talk

### Setting and result

In a cheap-talk game with **transparent motives**, an informed sender observes a state $\theta$, sends a costless message $m$, and induces an action $a$ from an uninformed receiver. Utilities take the form
$$
u_S(a),\qquad u_R(a,\theta).
$$
The sender’s preferences over actions are therefore independent of the state and common knowledge.

The payoff-preservation problem asks whether every equilibrium payoff pair can be reproduced in an equilibrium where the sender recommends a single action and the receiver follows each used recommendation with strictly positive probability. The receiver remains free to randomize, and the replacement equilibrium may change the information revealed.

**The answer is no.** There exists a game with six states and five actions admitting an equilibrium with payoffs
$$
(U_S,U_R)=\left(\tfrac12,1\right),
$$
yet no equilibrium using only the five designated action recommendations attains this pair, even without the positive-following requirement.

### The counterexample

Let the state be uniformly distributed over a rectangular grid,
$$
\Theta=\{0,1\}\times\{0,1,2\},
$$
and let the available actions be
$$
A=\{R_0,R_1,C_0,C_1,C_2\}.
$$

The receiver earns one for correctly guessing either the row or the column of the realized state, and zero otherwise. The sender earns one from every column action and zero from every row action. Formally,
$$
\begin{aligned}
u_R(R_k,(i,j))&=\mathbf1_{\{k=i\}},&
u_S(R_k)&=0,\\
u_R(C_l,(i,j))&=\mathbf1_{\{l=j\}},&
u_S(C_l)&=1.
\end{aligned}
$$

The finite state and action spaces are compact and metrizable, utilities are continuous, and the prior has full support. An admissible compact metrizable message space is
$$
M=A\times\Theta\times[0,1]^A\times[0,1]^\Theta.
$$
Fixing unused coordinates gives designated embeddings of actions, action lotteries, and posterior beliefs, with probability measures represented by their atom probabilities.

### Attaining the target

Let the sender report the true state through the state coordinate of the message. After every message, including unused ones, the receiver assigns probability one to its reported state $(i,j)$ and chooses
$$
L_{ij}=\tfrac12\delta_{R_i}+\tfrac12\delta_{C_j}.
$$

Beliefs are Bayesian on the equilibrium path. Both supported actions maximize receiver utility given the posterior. Every message gives the sender exactly one-half, making truthful reporting optimal. The receiver always guesses correctly, establishing the target payoff pair.

### Why five recommendations cannot suffice

The crux is that **the two payoff targets jointly force full revelation**. Suppose a replacement equilibrium using only designated action messages delivers $(v,1)$, where $0<v<1$.

Write $\rho(\cdot\mid m)$ for the receiver’s response lottery. Transparent motives imply that every sender type maximizes the same function,
$$
s(m)=\sum_{j=0}^{2}\rho(C_j\mid m).
$$

Sender optimality therefore makes all used messages equally valuable. Since their average value is $v$, every used message must induce column probability $v$ and row probability $1-v$. Alternating between messages inducing pure row and pure column actions would violate sender incentives.

Meanwhile, receiver utility is bounded above by one. Full support of the prior and $U_R=1$ imply that every message sent with positive probability at state $(i,j)$ must induce a response supported on $\{R_i,C_j\}$. Combining these restrictions uniquely determines the response:
$$
\boxed{\rho(\cdot\mid m)
=(1-v)\delta_{R_i}+v\delta_{C_j}.}
$$

Both actions receive positive probability. Consequently, the same lottery can be perfect at another state only if both its row and column coincide. Each message can serve at most one state.

Selecting one used message per state therefore requires an injection from six states into five recommendation labels, an impossibility.

### Scope

The obstruction applies to every interior sender payoff paired with perfect receiver performance. At the endpoints, revealing only the row or only the column suffices. The result depends on having exactly one designated message per action and concerns exact payoff preservation. Allowing distinguishable variants of recommendations would remove the counting bound.