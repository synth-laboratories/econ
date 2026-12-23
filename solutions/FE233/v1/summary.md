# Why the rounded reports are Bayesian posteriors

A forecast of $0.30$ is calibrated when the event occurs in $30$ percent of the cases carrying that forecast. Moving all those cases to a report of $0.25$ leaves their event share at $0.30$. The grid approximation instead changes how cases from the two states are allocated.

Fix either agent and denote the original posterior by $X$. At an old forecast $x$, put linear interpolation weights $h_i(x)$ on the two adjacent grid points $v_i=i/n$, using weight one at a node. For $x$ between $a$ and $b$, the weights at $a$ and $b$ are $(b-x)/(b-a)$ and $(x-a)/(b-a)$. Their sum is one, and their weighted average is $x$. Write $\ell_1(x)=x$ and $\ell_0(x)=1-x$ for the two state shares implied by the old forecast. The weight identities imply

$$
\sum_i\ell_t(v_i)h_i(x)=\ell_t(x)
$$

for each state $t$. Thus a target allocation of $\ell_t(v_i)h_i(x)$ to state $t$ and report $v_i$ uses precisely the available state-$t$ share.

When $\ell_t(x)>0$, the designer uses $K_t(i,x)=\ell_t(v_i)h_i(x)/\ell_t(x)$ as the probability of $v_i$ in that state. These probabilities sum to one. At a zero denominator the designer uses $h_i(x)$. Every target mass $\ell_t(v_i)h_i(x)$ then vanishes, because those masses are nonnegative and sum to zero. Consequently $\ell_t(x)K_t(i,x)=\ell_t(v_i)h_i(x)$ holds even at the endpoints.

To check pooling across old forecasts, let $Y$ be the new report. The designer uses the product of the two agents’ kernels conditional on the old state and reports. Summing over the other agent’s draw leaves $K_t(i,X)$ as the probability of $Y=v_i$. Old calibration gives $\mathbb E[\theta g(X)]=\mathbb E[Xg(X)]$ for any bounded measurable test $g$. Subtracting from $\mathbb E[g(X)]$ gives the corresponding equality for state zero. Taking $g(x)=K_t(i,x)$ therefore yields

$$
\mathbb P(\theta=t,Y=v_i)
 =\mathbb E[\ell_t(X)K_t(i,X)]
 =\ell_t(v_i)\mathbb E[h_i(X)].
$$

The total report mass is $\mathbb E[h_i(X)]$ and the state-one part is $v_i$ times this mass. A positive-mass report therefore has posterior $v_i$. At a zero-mass report the calibration identity is $0=0$. This argument uses test functions of the old forecast and applies even when every individual old forecast has probability zero.

For example, round the constant forecast $X=0.30$ to the grid of quarters. The rule sends total mass $0.80$ to $0.25$ and $0.20$ to $0.50$. The event masses under those two reports are exactly $0.20$ and $0.10$, respectively. The two event shares are therefore $0.25$ and $0.50$, and the total event mass is still $0.30$.

In namespace `FE233`, `hat_sum` proves the interpolation identities, `kernel_times_likelihood` covers the zero denominator, and `kernel_calibrated` and `rounded_feasible` establish calibration after the joint draw. [Full argument](manuscript.md)
