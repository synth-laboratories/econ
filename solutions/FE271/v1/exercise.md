**Counterfactual.** Keep the lesson’s rational $4\times4$ ratio game, with $0<\zeta<1$, sufficiently small positive rational $a,e$, $12a\le1-\zeta$, and unique uniform saddle $z^*=(o,o)$. Retain simultaneous Euclidean projection, the common constant step $\eta>0$, and $F=(\nabla_xV,-\nabla_yV)$, but change the second update to use the predictor as its base:
$$
u_t=\Pi_Z(z_t-\eta F(z_t)),\qquad
z_{t+1}=\Pi_Z(u_t-\eta F(u_t)).
$$
Keep the lesson’s weak-direction coordinates and scaling $\tau=\eta e$, $r=ac=\sqrt{10\tau}$.

Which precise steps of the large-step pure-cycle argument and the small-step damping-versus-resonance argument survive or break under this modification? What last-iterate separation guarantees, including their step-size ranges and quantifiers, are still established by the lesson’s arguments?