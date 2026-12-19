# Is Blackwell-Connectedness Necessary for Competitive Persuasion?

*FE-196 · Graduate microeconomics · Research note*

## Setting and result

Consider two senders who simultaneously choose experiments before observing a binary state. A receiver observes their choices and realized messages, then updates by Bayes’ rule. Each experiment profile induces a probability distribution $\mu$ over posterior beliefs $p$. Sender $i$’s expected payoff is $\mu(u_i)=\int u_i(p)\,d\mu(p)$, where $u_i$ is unrestricted. Competition generates pure-strategy Nash equilibria, while collusion maximizes aggregate sender welfare $W(\mu)=\mu(u_1)+\mu(u_2)$.

An environment is **Blackwell-connected** if each sender, holding the other’s experiment fixed, can unilaterally implement every feasible posterior law weakly more informative than the current law.

The question attributed to Kamenica (2019) is whether connectedness is necessary for competition to prevent collusion from producing strictly more information, uniformly over sender preferences.

**Theorem.** Under finite feasible experiment menus, Blackwell-connectedness is sufficient but not necessary for the guarantee
$$
\boxed{\neg(\mu_{\mathrm{coll}}\succ_B\mu_{\mathrm{eq}})}
$$
for every preference pair, every pure equilibrium, and every collusive optimum unique in its posterior law.

Sufficiency follows immediately. If a collusive outcome weakly dominates an equilibrium outcome, connectedness lets each sender implement it unilaterally. Equilibrium implies that neither sender gains. Summing their incentive constraints gives $W(\mu_{\mathrm{coll}})\leq W(\mu_{\mathrm{eq}})$. Optimality and uniqueness then force equality of the two laws.

## The counterexample

Take a fair binary prior. Each sender chooses **quiet**, **toss**, or **reveal**, corresponding to truthful revelation probabilities $0,1/2,1$. Otherwise the experiment sends an erasure. The senders use independent randomization, independent of the state.

With individual revelation rates $r_1,r_2$, the receiver learns the state whenever either experiment reveals it. Joint erasure leaves the prior unchanged. Consequently,
$$
r=1-(1-r_1)(1-r_2),\qquad
\mu_r=(1-r)\delta_{1/2}+\frac r2(\delta_0+\delta_1).
$$

The feasible joint revelation rates are

| | Quiet | Toss | Reveal |
|---|---:|---:|---:|
| Quiet | $0$ | $1/2$ | $1$ |
| Toss | $1/2$ | $3/4$ | $1$ |
| Reveal | $1$ | $1$ | $1$ |

These laws satisfy $\mu_t\succeq_B\mu_r$ exactly when $t\geq r$. Increasing revelation splits additional mass at $1/2$ equally between the extremes, producing a mean-preserving spread. Conversely, the convex test $s(p)=(2p-1)^2$ has expectation $r$, so Blackwell dominance requires a weakly higher revelation rate.

Connectedness fails at quiet–quiet. Toss–toss produces the strictly more informative law $\mu_{3/4}$, yet either sender acting alone can achieve only rates $0,1/2,1$.

## Why the guarantee survives

The crux is that equilibrium restricts expected payoffs, while connectedness requires exact implementation. The missing law satisfies
$$
\mu_{3/4}=\tfrac14\mu_0+\tfrac34\mu_1.
$$

More generally, every posterior payoff function $f$ induces an affine expected payoff
$$
U_f(r)=f(1/2)+r\Delta_f,\qquad
\Delta_f=\frac{f(0)+f(1)}2-f(1/2).
$$

At any equilibrium with $r<1$, either sender can force full revelation. Hence
$$
U_{u_i}(1)-U_{u_i}(r)=(1-r)\Delta_{u_i}\leq0,
$$
implying $\Delta_{u_i}\leq0$ for both senders. Every more informative feasible outcome therefore satisfies
$$
\boxed{W(\mu_t)-W(\mu_r)
=(t-r)(\Delta_{u_1}+\Delta_{u_2})\leq0.}
$$

When $r=1$, no strictly more informative outcome exists. Thus the welfare bound holds universally, and uniqueness delivers the theorem.

The result is nonvacuous. With $u_1(p)=u_2(p)=-(2p-1)^2$, quiet–quiet is an equilibrium and uniquely maximizes welfare $W(\mu_r)=-2r$.

## Scope

The argument concerns pure experiment choices from restricted menus. Allowing arbitrary independent revelation rates restores connectedness in this example. Uniqueness is also essential. With identically zero payoffs, every profile is both an equilibrium and a welfare maximizer, including strictly ordered outcomes. Finally, the general guarantee permits Blackwell incomparability, although the counterexample’s feasible laws are totally ordered.