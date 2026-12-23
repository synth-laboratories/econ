# Supplied mathematical argument

These are scoped notes provided for rederivation. The submission must independently check all calculations and justify any corrections.

### Series formula

For an integer \(n\ge1\) form the integer matrix \(A_n\) with columns indexed in lexicographic order by triples \((t,i,j)\), where \(t\in\{0,1\}\) and \(0\le i,j\le n\). Its \(2+2(n+1)\) rows are specified by the following column entries.

- The first two entries are \(1,t\).
- For each \(k=0,\dots,n\), the next block has entry \((nt-i)\mathbf1_{\{i=k\}}\).
- For each \(k=0,\dots,n\), the last block has entry \((nt-j)\mathbf1_{\{j=k\}}\).

Put \(b=(1,p,0,\ldots,0)^{\mathsf T}\). For every nonempty subset \(J\) of independent columns put

\[
D_J=\det(A_J^{\mathsf T}A_J),\qquad
z_J=\operatorname{adj}(A_J^{\mathsf T}A_J)A_J^{\mathsf T}b.
\]

Keep the subset precisely when \(z_J\ge0\) coordinatewise and \(A_Jz_J=D_Jb\). This is a finite list of affine comparisons in \(p\) with integer coefficients. In lexicographic subset order, form a list of the numbers

\[
s_J=\frac{1}{D_J}\sum_{(t,i,j)\in J}(z_J)_{(t,i,j)}
               \left(\frac{|i-j|}{n}\right)^\alpha.
\]

Define \(L_n(p,\alpha)\) by starting at \(0\) and folding this list with \((u,v)\mapsto (u+v+|u-v|)/2\). The exact answer is

\[
\boxed{\displaystyle
  V(p,\alpha)=\sum_{m=0}^{\infty}
               \big[L_{2^{m+1}}(p,\alpha)-L_{2^m}(p,\alpha)\big].}
\]

The summands are nonnegative. The partial sum through \(m=M-1\) equals \(L_{2^M}\) and has error at most \(2\alpha\,2^{-M}\). At least one maximizing structure is specified below. Conditional independence of the private signals is unnecessary.

## Argument

### Posterior calibration and the finite formula

Let \(K=\{0,1\}\times[0,1]^2\). A probability \(\mu\) on \(K\) is feasible exactly when the state has mean \(p\) and, for both \(k=1,2\),

\[
\int_K (t-x_k)f(x_k)\,\mathrm d\mu=0
     \qquad\text{for every continuous } f:[0,1]\to\mathbb R.                 \tag{1}
\]

Necessity follows by conditioning on each actual signal and then on its posterior. For sufficiency the signed finite Borel measure \(B\mapsto\int(t-x_k)\mathbf1_{\{x_k\in B\}}\,\mathrm d\mu\) vanishes by uniqueness from its continuous integrals. Take the private signal to be the coordinate itself, so its posterior is \(x_k\) almost surely.

When the coordinates are confined to \(0,1/n,\ldots,1\), the condition is exactly \(A_nw=b\), \(w\ge0\), where \(w\) is the vector of atom probabilities. For example, testing (1) on the finitely many polynomial cardinal functions gives the two blocks of equations. The objective is linear in \(w\) with coefficients \((|i-j|/n)^\alpha\). The feasible polytope is nonempty since both agents can learn the state perfectly. It is compact by the first row of \(A_n\).

Among its maximizing vectors, take one with the smallest number of positive entries. If these columns were dependent, a nonzero vector \(h\) supported on them would satisfy \(A_nh=0\). Either direction is feasible for sufficiently small steps, so optimality forces the objective derivative along \(h\) to vanish. The first row implies both signs occur in \(h\). Moving along \(h\) until a positive entry first becomes zero would preserve feasibility and objective, a contradiction. Thus the maximizing support is enumerated above. Conversely, each retained \(J\) yields the feasible vector \(z_J/D_J\) on \(J\) and zero elsewhere. The adjugate formula is valid since the Gram matrix is positive definite for independent columns. The fold therefore gives the exact best value on this grid. At \(n=1\), each posterior equals \(\theta\) almost surely and \(L_1=0\). The dyadic grids are nested, so their optimal values increase.

### Uniform finite-grid approximation with the prior fixed

A deterministic rounding of \(X_k\) can destroy calibration. Calibrated randomized rounding gives a bound without changing the prior. For each \(x\in[0,1]\), let \(a,b\) be the adjacent grid points bracketing \(x\). Write \(w_v(x)\), \(v\in\{a,b\}\), for the linear interpolation weights with sum 1 and \(\sum_v vw_v(x)=x\). At a grid point use the single weight 1 at that point. Given \(\theta=t,X_k=x\), produce a new signal \(Y_k\) by choosing \(v\) with probability

\[
\Pr(Y_k=v\mid\theta=t,X_k=x)=
\begin{cases}
 v w_v(x)/x & t=1, x>0,\\
 (1-v)w_v(x)/(1-x) & t=0, x<1.
\end{cases}
\]

Use the point mass at \(x\) in the remaining endpoint cases. These are probability kernels by the two weight identities. The designer can apply both kernels with independent fresh randomness conditional on the old triple. Marginally, conditional on \(X_k=x\), the joint mass for \(\theta=1,Y_k=v\) is \(v w_v(x)\), and the total mass for \(Y_k=v\) is \(w_v(x)\). The formulas remain true at \(x=0,1\) by calibration of \(X_k\). Integrating establishes calibration of \(Y_k\) with the original prior. Thus the new signals themselves are exact posterior values on the grid, and almost surely \(|Y_k-X_k|\le1/n\). On \([0,1]\), \(u\mapsto u^\alpha\) is \(\alpha\)-Lipschitz. The induced payoff changes by at most \(2\alpha/n\). This proves for every feasible original structure that its value is at most \(L_n+2\alpha/n\). Each \(L_n\) is itself attained by a feasible structure, proving the series and its error bound.

### A maximizing experiment
At each dyadic resolution select a feasible maximizer from the finite formula. A weak limit point of these probability measures on state and posterior coordinates exists by compactness. Test calibration against continuous functions to carry it to the limit. The prior and payoff are continuous integrals and the error tends to zero. Draw the triple under this limit law and privately report each agent's own coordinate. This construction may use classical choice.
