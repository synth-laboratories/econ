# Can fixed observation lists beat two signals per generation for everyone?

Each generation has the same number of people in the same recurring positions. Everyone sees a fresh private signal about a binary state and the posterior reports of selected people one generation earlier. Private signals have independent Gaussian noise conditional on the state. The question is how quickly information accumulates at the least informed positions.

Measure a report by how many independent private signals would convey as much information. Divide that effective count by the number of generations so far. With $K$ people and everyone watching the whole previous generation, the rate approaches $2-1/K$. Seeing a crowd adds surprisingly little because many people repeat the same evidence.

### Can selective listening beat two for everyone?

**No, if each position always watches the same list.** Some position has upper limiting rate at most $2-1/K$. Even asymmetric lists obey that ceiling. Full observation is therefore optimal for this particular guarantee.

The key is to count shared evidence just once. Represent each observed report by its weights on the private signals. For Gaussian signals the information available from several reports is the squared length of a projection onto the directions those reports span. The proof bounds how much pooled information a closed collection of predecessor lists can add. Fixed lists force at least one recurring position to face that bound.

### What changes if the lists can change?

A network with 298 positions divides them into two equal teams. Between occasional meetings, each member of the first team listens to just one teammate and everyone in the second team listens to that entire team. At meetings the next generation sees both teams. The intervals between meetings grow.

The teams retain differently weighted records of common evidence. Combining those records can cancel part of the shared noise. Pooling at the right dates gives enough of a lead to keep each position above two on the cumulative measure from the second generation onward.

This does not give everyone two new signals in every generation. Individual rates can fluctuate indefinitely. If all positions’ cumulative rates settle at ordinary limits, at least one limit must respect the original ceiling. Simply repeating a fixed cycle of observation lists also cannot sustain the improvement.

[Dasaratha and He, Aggregative Efficiency of Bayesian Learning in Networks, August 2023 draft, §4.1](https://arxiv.org/pdf/1911.10116v8#page=16) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review](review/decision.md)

FE152 · Lean checked · Human review pending
