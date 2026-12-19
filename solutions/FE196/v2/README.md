# Is Blackwell-Connectedness Necessary for Competitive Persuasion?

FE196 · v2 · Lean checked · Human technical review pending

This alternative proof uses two states and identical menus of erasure experiments. It preserves the [original proof](../v1/README.md) and its unique-optimum assumption. Both address [Kamenica (2019), footnote 65](https://www.kevindorst.com/uploads/8/8/1/7/88177244/kamenica_-_bayesian_persuasion_and_information_design_-_2019.pdf#page=18). No priority claim is made.

The main theorem `resolution` disproves necessity. A separate result, `every_optimum_iff`, treats the stronger requirement that **every** tied optimum satisfy the guarantee in the formalized binary-state environment. With zero payoffs, every choice is an equilibrium and a welfare optimum. That stronger requirement therefore rules out any strictly ordered feasible pair. Other comparisons between sets of optima remain outside this result.

[summary.md](summary.md) · [manuscript.md](manuscript.md) · [lean/Solution.lean](lean/Solution.lean) · [review/scope.md](review/scope.md) · [exercise.md](exercise.md) · [provenance.json](provenance.json) · [traces/README.md](traces/README.md)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

Harbor offline check · release-1219-lean-fe-196-002
