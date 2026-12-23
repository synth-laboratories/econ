# Statement assessment

FE278 · v1 · 2026-12-23 · GPT-6.2 Sol · Human review pending

A fresh, tool-free reviewer received the question, prior-work comparison, verified Lean file, manuscript, technical note, teaching page, exercise and marking key. The report below is the recorded model output. The [review trace](../traces/scope-03.zip) contains the exact packet and disposition. The [compiler evidence](../lean/replay.json) is separate.

ACCEPT

## Separate edge balance under asymmetric dependence

The strongest objection is that the price condition balances only the combined mass of the two edges. Opposite residual masses can survive, and a transfer that cancels them could make an assigned weight negative or reverse a tail inequality.

A concrete test is $g(a,b)=f(a,b)+\delta(a-b)$ with $\delta=1/10000$ and $f$ the stated center. This perturbation preserves positivity and unit mass, and its sum norm is $3\delta$. It changes the interior weight by $4\delta(a-b)$, which integrates to zero on each excluded triangle. The center’s balancing price therefore also balances this test density. The integral of $a-b$ over the right-assigned sale region is $1/6-p^3/12$. The first term comes from the full diagonal half, and the second from the excluded triangle in coordinates $a+b,a-b$. The resulting right residual mass is

$$
d=\delta\left(-\frac16+\frac{p^3}{3}\right)<0.
$$

The prescribed transfer removes weight from the right assignment on $[11/20,3/4]\times[1/4,9/20]$, as required. Reversing the perturbation reverses the sign and selects the other rectangle.

For general neighbors, `surplus_sum` and `surplus_close` give opposite residual masses and $|d|\le1/500$. The two rectangles lie strictly in their respective sale halves. Their donor weight is at least $5/48-3/2000>1/20$, and the transfer density is at most $1/20$ in magnitude. The computed marginals cancel each residual mass separately. The correction vanishes near both endpoints. In the middle, the decreasing ratio $(5+4s)/(1+8s)$ gives the reference sign property used in `corrected_tails`. The initial or terminal reference integral has a margin of $1/125$ or $1/90$, respectively, against an error of at most $1/250$. The transfer therefore preserves the required tail direction.

## Statement and quantifiers

`FE278.resolution` fixes $f(a,b)=45/(1+4a+4b)^3$. For every `FE278.Density` within strict `FE278.densityDist` distance $1/2000$, it supplies a price in $[9/20,23/50]$ whose `FE278.bundle` satisfies `FE278.Maximizes` and has `FE278.menuSize` equal to two. The price is quantified inside the choice of density. The ball is relative to the admissible densities and contains its center. `FE278.negative_answer` instantiates the question’s universal claim at $k=2$, that center, and that radius, then contradicts it with the supplied maximizer. Existence is explicit.

The density fields impose unit mass on the full square. The center’s mass evaluates to $(45/32)(1-2/5+1/9)=1$. The derivative fields are actual interior slice derivatives, with unique continuous traces on the closed square. The slice identity extends to boundary slices by continuity and gives the one-sided endpoint interpretation. Values of the ambient functions off the square impose no additional restriction. The distance sums three separate suprema on the closed square. The density stays above $45/9^3-1/2000>0$. The interior weight stays above or equal to $5/243-3/2000>0$ because its perturbation is bounded by $3/2000$ in the sum norm.

## Revenue, feasibility, and cutoff types

`FE278.Mechanism` has Borel allocation probabilities in the square and Borel nonnegative payments, with weak incentive compatibility for every type and report and participation at every type. The product measure in `FE278.revenue` is restricted Lebesgue measure. The joint density can be asymmetric and dependent.

The two incentive inequalities give coordinate utility increments between zero and the coordinate increment. At differentiability points the assigned probability is the slice derivative, including when the report is tied. Bounded payments and utilities, continuous density fields, and absolute continuity on slices justify the Fubini and integration-by-parts steps in `revenue_parts`. The right and top terms enter positively and the interior term negatively. The lower faces vanish through the coordinate factors. `weight_mass` gives total interior weight equal to one plus the two edge masses. The excluded mass is continuous in price. At the center its shortfall and excess at the respective price endpoints are $41/10976$ and $17117/2863288$, both exceeding the perturbation bound $3/2000$. This verifies the crossing used in `cutoff_exists`.

In `bundling_certificate`, the bundle’s utility advantage is nonpositive below the cutoff and increases weakly along each coordinate toward the upper edges within the sale region. Replacing interior evaluations by edge evaluations therefore gives a lower bound on the revenue advantage. Each corrected residual has zero mass and a nonpositive primitive, so integration by parts against the nondecreasing edge advantage gives a nonnegative contribution. The comparison covers every feasible randomized rival. The bundle assigns both goods at equality, with zero utility. It assigns the outside option at the origin and the bundle at $(1,1)$. `FE278.menu` counts the range everywhere and adjoins the outside option by set insertion.

## Exposition, attribution, and disposition

The manuscript’s proof matches the declarations. The technical note’s $1/250$ middle-tail bound follows from the displayed margins. The one-pager could clarify its opening count by saying “distinct allocation and payment pairs assigned anywhere on the square.” The exercise and key correctly distinguish uniform closeness from derivative control. For example, adding $n^{-1/2}\sin(2\pi n a)$ preserves mass and eventually preserves positivity, while making the interior weight negative near $a=1$ for large $n$. This defeats the certificate’s positivity guarantee and leaves the optimal menu for that sequence undetermined.

The supplied comparison credits Lahr, Niemeyer and Pycia with the uniform-topology result and the stronger-topology question. It credits earlier revenue identities and bundling certificates, including the close symmetric dependent case of Chen and Gui. The scope established here is stability throughout an explicit neighborhood allowing asymmetric dependence. The checker receipt supplies evidence of derivability, and the mathematical and definitional checks support acceptance. The completeness of the literature comparison, any priority assessment, and publication approval remain matters for human judgment.
