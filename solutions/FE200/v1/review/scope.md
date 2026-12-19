ACCEPT

The supplied resolution refutes the universal monotonicity claim in the stated pilot model. The counterexample is nonvacuous, uses a common network and volume, and establishes the strict inequality in the required direction.

### 1. Counterexample and independent verification

`Evacuation.Example.completion_witnesses` establishes the following two equilibria on `Evacuation.Example.graph`.

| Quantity | Lower inflow | Higher inflow |
|---|---:|---:|
| Total volume | 43 | 43 |
| Source rate | 24 | 30 |
| Injection ends | $43/24$ | $43/30$ |
| Last arrival | $300/7$ | $6003/140$ |

The increase in completion time is exactly

$$
\frac{6003}{140}-\frac{300}{7}=\frac3{140}>0.
$$

I independently reconstructed the piecewise-affine queue dynamics using exact rational arithmetic, propagating the prescribed route flows through the network in topological order. I checked all six possible source–sink paths, including the unassigned path through `xb` and `long`, at every breakpoint of their actual arrival functions. Both schedules satisfy shortest-path optimality. This check used exact affine calculations, without time discretization.

### 2. Statement and model audit

| Potential objection | Finding |
|---|---|
| Restricted network class | `FasterNeverLater` quantifies over arbitrary finite vertex and arc types. The witness is a six-vertex, nine-arc directed acyclic network. |
| Changed network or volume | Both witnesses use the identical `graph` and volume 43. |
| Degenerate parameters | `Network` enforces positive capacities, nonnegative delays and distinct terminals. `Example.reachable` establishes connectivity. |
| Artificial source supply | `Traffic.Supplies` imposes the full Lebesgue measure identity. Departure at $m/r$ implements constant inflow until exhaustion. |
| Fictitious queue inputs | `Network.Equilibrium.actual` equates cumulative inputs with actual route traversals at every clock time and excludes infinite mass. |
| Restricted deviations | `Network.Equilibrium.optimal` quantifies over every connecting finite route, independently of the five assigned route populations. |
| Assumed equilibrium | `Network.Certificate.realize` derives equilibrium from the certificate. The final theorem assumes no equilibrium witnesses. |
| Incorrect completion objective | `Network.Completes` takes the least almost-everywhere upper bound of actual absolute arrival times. `Traffic.Supplies.last` establishes endpoint sharpness. |
| Incorrect theorem direction | `resolution` proves `¬ Evacuation.FasterNeverLater`. `reverse_of_certificates` uses a strictly later higher-rate completion to contradict the universal weak inequality. |

The independent equilibrium selections in `FasterNeverLater` are appropriate for the universal comparison. A single admissible pair violating it suffices.

### 3. Reconstruction of the proof

`Queue.leave` implements the initially empty deterministic FIFO server through the reflection formula

$$
T_e(t)=d_e+\frac{A_e(t)}{c_e}
+\sup_{0\le s\le t}\left(s-\frac{A_e(s)}{c_e}\right).
$$

`Queue.leave_at_label` establishes this formula at the proposed vertex clocks. `Queue.tracks_busy` and `Queue.tracks_free` supply the local capacity conditions. `Example.Segment.join` preserves accumulated mass across switches, preventing any implicit queue reset.

`Network.Certificate.trace` establishes actual transport and cumulative entries. `Network.Certificate.lower` uses FIFO to bound every alternative route, including deviations reaching intermediate vertices after assigned input has ended. Together these establish genuine route optimality.

The economic mechanism is a delayed activation of the route using `xt`. The sink clock initially equals cumulative mass. Once that route becomes competitive, its slope falls to $10/21$. The switch occurs at

$$
\gamma_{24}=\frac{470}{11},\qquad
\gamma_{30}=\frac{9409}{220}.
$$

The higher inflow postpones this switch in mass coordinates by $9/220$. Consequently,

$$
C_{30}-C_{24}
=\left(1-\frac{10}{21}\right)\frac9{220}
=\frac3{140}.
$$

The ten explicit segment proofs underlying `slow_schedule` and `fast_schedule` establish the schedules through rational arithmetic.

### 4. Ambiguities and formalization boundaries

- **Almost everywhere versus every departure time.** `Equilibrium.optimal` is measure-theoretic. The explicit affine construction also supports pointwise optimal routing throughout each interval and at its endpoints through `Row.tight_inside`. Null-set choices therefore do not create the reversal.
- **Last arrival.** The formalization uses essential completion time. The continuous, strictly increasing sink clocks make this coincide with the limiting arrival of the final injected mass.
- **Equilibrium selection.** The result refutes universal monotonicity across equilibrium pairs. It does not independently establish equilibrium uniqueness or characterize best and worst equilibrium selections.
- **Queue-model correspondence.** The standard reflection formula is the primitive server definition. A separate general equivalence theorem with a differential fluid-queue formulation is outside the file. The formula and explicit continuous piecewise-affine witness are consistent with the pilot assumptions.

### 5. Proof integrity

I found no visible `sorry`, custom axiom, shadowed target, circular equilibrium assumption, or numerical approximation substituted for proof. The auxiliary certificate conditions are sufficient construction conditions and do not narrow the target proposition.

I could inspect the supplied source and independently verify the mathematical counterexample. The execution environment did not provide a Lean runner or the actual output of `#print axioms resolution`, so I cannot independently attest to compilation or the final kernel dependency list.

**Verdict:** The mathematical statement and supplied proof construction faithfully resolve the pilot question negatively. I find no substantive statement-level blocker.