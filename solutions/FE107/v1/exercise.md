### Counterfactual — Complementary projects

Two independent binary projects each succeed with probability $p=10^{-5}$. Replace diminishing returns with a payoff that requires both projects to succeed:

$$
f(x_1,x_2)=
\begin{cases}
M=\dfrac{1}{2p^2},&x_1=x_2=1,\\
-1,&\text{otherwise}.
\end{cases}
$$

The sender commits before realization, and the receiver accepts exactly when the posterior expected payoff is strictly positive. Product policies may use arbitrary finite local message alphabets.

Set $q=1/2$, $t=q/4$, $\eta=t^2/128$, $U=E[f_+]$, and $d=U/t$. Retain the lesson’s definitions of $T(v)$, $C(v)$, and $w_i(y)$.

**Question.** Does joint persuasion still achieve $q$? Which of the first three proof stages is the first to fail, and what precise inequality breaks? Determine whether a product experiment nevertheless achieves the theorem’s numerical guarantee $q^4/2^{22}$ in this instance. What does this establish about the distinction between failure of the proof and failure of the guarantee?