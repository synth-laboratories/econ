[FrontierEcon](../../../README.md) / Social learning / FE189

# Multiple stationary Bayesian equilibria on a fixed observation network

**Counterexample** · v1 · 17 December 2026 · Human review pending

[Paper (PDF)](paper.pdf) · [Short explanation](summary.md) · [Lean proof](lean/Solution.lean) · [Scope review](review/scope.md) · [Traces and prompts](traces/README.md)

**Does a fixed network determine a unique way to learn?** No, under the stationary conditional-mean formulation studied here. One network supports at least three distinct stationary linear Bayesian equilibria, even with the same underlying shocks.

![Reports from C and D reach A and B. Reports from A reach C, and reports from B reach D.](network.svg)

## Why multiplicity is possible

Suppose two neighbors give similar estimates. They might have received independent evidence, or they might be repeating the same old news. To decide how much to trust them, you need to know how they learned.

Here, A and B both listen to C and D. In the next period C listens to A and D listens to B. Each group passes some common information back around the loop. A negative weight on one report can cancel noise shared with another. The best weights depend on how much noise survives, and the weights themselves determine how much survives.

The proof finds three disjoint intervals where those beliefs about inherited noise become self-consistent. It then constructs the full reporting processes and checks optimality for each. Three is a lower bound.

[Read the argument](manuscript.md) · [Try a change in the assumptions](exercise.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

## Sources and scope

The motivating question comes from [Dasaratha, Golub and Hak (2023), *Learning from Neighbors about a Changing State*](https://bengolub.net/wp-content/uploads/2021/11/LNCS3.pdf#page=11). The example uses directed observation, one period of memory and unrestricted real coefficients. It does not settle variants that require self-observation or nonnegative weights.

The research argument and formalization were AI-generated. The [model review](review/scope.md) evaluates the benchmark formulation. Human review of the match to the paper and a priority assessment remain outstanding.

## Checking the proof

The [source](lean/Solution.lean) compiled locally against cached dependencies with Lean 4.36.0. The theorem `resolution` reports only `propext`, `Classical.choice` and `Quot.sound`. The [run record](provenance.json) includes the source digest. The [trace archive](traces/README.md) contains all 29 Harbor calls and 10 downstream editorial calls, including failed compiler passes and both manuscript revisions.

From the repository root with Elan installed, the proposed clean checkout procedure is

```sh
cd solutions/FE189/v1/lean
lake update
lake exe cache get
lake env lean Solution.lean
```

## Version history

**v1** · Research draft, 17 December 2026. Reference this draft as FrontierEcon FE189 v1, *Multiple stationary Bayesian equilibria on a fixed observation network*.

[Corrections and prior work](../../../CONTRIBUTING.md#corrections-and-earlier-work)
