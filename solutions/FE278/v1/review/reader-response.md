1. The buyer privately knows both values, which lie in \([0,1]\) and add when the buyer receives both goods. The seller has zero costs and can offer outright purchases or lotteries. Each distinct allocation and payment pair counts as one menu entry, including the option to receive nothing and pay zero.

2. There must be a center density \(f\) and a radius \(\varepsilon>0\) such that **for every** admissible \(g\) within that radius in the stated \(C^1\) norm, **there exists** a price \(p(g)\) at which the bundle and the outside option form an optimal menu. The price may depend on \(g\), and the existence of one such optimal menu is sufficient.

3. Each menu entry gives affine utility with coordinate slopes equal to the probabilities of receiving the goods. Those slopes lie in \([0,1]\). When one value rises by \(h\ge 0\), every entry gains between \(0\) and \(h\), so their maximum gains between \(0\) and \(h\) as well. Bundle utility gains exactly \(h\) within the sale region. Thus its utility advantage over any truthful rival is nondecreasing in each coordinate there.

4. Let \(\Delta=u_{\mathrm{bundle}}-u_{\mathrm{rival}}\) and \(w=3g+xg_x+yg_y\). Integration by parts writes the revenue advantage as
   \[
   \int_0^1\Delta(1,t)g(1,t)\,dt+
   \int_0^1\Delta(t,1)g(t,1)\,dt-
   \int_{[0,1]^2}\Delta w.
   \]
   The perturbation changes \(w\) by at most \(3/2000\), while its center value is at least \(135/9^4\), so \(w>0\). Below the cutoff, \(\Delta\le 0\) by participation, so the subtracted interior term contributes nonnegatively. In the sale region, assigning each portion of \(w\) to a coordinatewise higher point on an edge weakly increases the value of \(\Delta\) it carries. If the transported mass matches the edge weights, the edge terms cover the original sale-region integral.

5. Combined balance can leave one edge with more assigned mass than it can absorb. Even balance on each edge can leave too much mass in an upper segment. For each edge and every \(t\), the assigned interior mass whose coordinate along that edge is at least \(t\) must be at most the edge mass on \([t,1]\). With equal total masses on each edge, these inequalities allow matching by quantiles while moving that coordinate only upward. The page gives the required inequalities qualitatively. Verifying the stated radius also requires quantitative bounds on the reassignment and the available slack.

6. Write \(g_n=f+a_n\sin(2\pi n x)\), with integer \(n\), \(a_n\to0\), and \(na_n\to\infty\). The sine integrates to zero, so normalization survives. The densities remain smooth, positive for small enough amplitudes, and uniformly close to \(f\). Their \(y\)-derivative is unchanged, but the maximum change in the \(x\)-derivative is \(2\pi n a_n\). Moreover, at points with \(x\ge 1/2\) where the cosine is \(-1\), the sine vanishes and \(w_{g_n}=w_f-2\pi n a_n x\), which is eventually negative. The certificate therefore loses interior positivity as well as its derivative-based guarantee on the edge inequalities. It leaves open whether bundling is optimal for these densities and whether larger menus are required.