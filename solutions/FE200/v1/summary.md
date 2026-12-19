# Faster source inflow can delay equilibrium evacuation

[José Correa (4 October 2026)](https://www.dii.uchile.cl/~jcorrea/papers/Manuscripts/2022CCOcounterexample.pdf) previously disproved the conjecture with seven vertices and eleven arcs. This Lean proof gives a different counterexample with six vertices and nine arcs.

**Increasing the rate at which travelers enter a network can increase the time required to evacuate them.** A six-vertex, nine-arc acyclic network with total traffic volume $43$ admits dynamic equilibria in which raising the source inflow rate from $24$ to $30$ delays the last arrival by exactly $3/140$.

### Setting and problem

A continuum of infinitesimal travelers enters a network at constant rate $r$. Each traveler has a fixed departure time and chooses a route minimizing her actual arrival time, taking congestion as given. Arcs operate as initially empty deterministic FIFO queues with fixed service capacities, unlimited storage and fixed transit delays.

Index travelers by cumulative departure mass $m\in(0,43]$. Their departure time is $L_s(m)=m/r$. Write $L_v(m)$ for the earliest attainable arrival time at vertex $v$. Equilibrium completion is the essential supremum of assigned sink arrival times, which equals $L_t(43)$ in the construction.

The question, attributed to Correa, Cristi and Oosterwijk (2022), is whether advancing every departure by increasing $r$ necessarily weakly advances completion.

### The counterexample

The network has vertices $s,a,x,b,y,t$. Each arc below is labeled by its capacity and free-flow transit time.

| Arc | $(c,d)$ | Arc | $(c,d)$ | Arc | $(c,d)$ |
|---|---|---|---|---|---|
| $s\to a$ | $(15,0)$ | $a\to y$ | $(5,0)$ | $b\to y$, long | $(4,7/2)$ |
| $s\to b$ | $(4,1)$ | $x\to b$ | $(1,0)$ | $y\to t$ | $(1,0)$ |
| $a\to x$ | $(6/5,0)$ | $b\to y$, short | $(1,0)$ | $x\to t$ | $(2,40)$ |

Initially, everyone traverses the unit-capacity bottleneck $y\to t$, giving $L_t(m)=m$. The bypass $x\to t$ becomes competitive when

$$
L_x(m)+40=m.
$$

The crux is that faster injection changes upstream route choices, eventually delaying access to the bypass. More traffic must consequently traverse the bottleneck before the bypass becomes attractive.

### Constructing and verifying equilibrium

The proof constructs five successive intervals of constant route shares and continuous, piecewise-affine arrival clocks for each source rate. Their boundaries correspond to the direct arc $s\to b$ becoming competitive, the queue on $a\to x$ emptying, and the long parallel arc and bypass successively becoming competitive.

For an arc with cumulative input $A$, capacity $c$ and transit delay $d$, the exact FIFO exit time is

$$
T(\tau)=d+\frac{A(\tau)}c+
\sup_{0\leq\sigma\leq\tau}
\left(\sigma-\frac{A(\sigma)}c\right).
$$

Let $f$ denote assigned arc mass per unit departure mass. On each affine interval, the construction checks either the busy condition $L_v\geq L_u+d,\ f=cL_v'$, or the free condition $L_v\leq L_u+d,\ f\leq cL_u'$.

These checks preserve queue history across intervals and establish

$$
T(L_u(m))=\max\{L_u(m)+d,L_v(m)\}.
$$

Every assigned route attains its successive vertex clocks. FIFO ensures that no alternative route arrives earlier, establishing consistency and individual optimality.

### Where the reversal occurs

Before the long parallel arc becomes competitive, $L_b=1+m/r$ and $L_y=m/6$. Their difference reaches $7/2$ at

$$
\delta_r=\frac{9/2}{1/6-1/r},
\qquad
\delta_{24}=36,\quad\delta_{30}=\frac{135}{4}.
$$

The earlier switch under faster injection increases the share traversing $a\to x$ from $1/30$ to $1/10$, rebuilding its queue. Its arrival-clock slope rises to $(1/10)/(6/5)=1/12$, while the slower schedule retains slope $7/120$.

The faster schedule's initial advantage at $x$ therefore reverses by mass $36$:

$$
L_x^{30}(36)-L_x^{24}(36)
=-\frac3{160}+\frac94\left(\frac1{12}-\frac7{120}\right)
=\frac3{80}.
$$

Both clocks subsequently advance at slope $1/12$. Solving the bypass indifference condition gives switching masses

$$
\gamma_{24}=\frac{470}{11},\qquad
\gamma_{30}=\frac{9409}{220}.
$$

Afterward, the sink slope falls to $z=10/21$. The bottleneck carries share $z$, and one tenth of that share traverses $a\to x$. Saturation there requires $1-z+z/10=(6/5)z$.

Consequently, $C_r=\gamma_r+\frac{10}{21}(43-\gamma_r)$, yielding

$$
C_{24}=\frac{300}{7},\qquad C_{30}=\frac{6003}{140},
$$

$$
\boxed{C_{30}-C_{24}=\frac{11}{21}\frac9{220}
=\frac3{140}>0.}
$$

**Scope.** This exact counterexample refutes universal completion-time monotonicity across equilibrium pairs. It establishes neither equilibrium uniqueness nor a general prescription for optimal inflow regulation or welfare maximization.