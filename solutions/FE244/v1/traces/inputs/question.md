# FE244 · The bandit regret frontier in sequential persuasion

Under terminal-node feedback, can sender regret of order T^α coexist with receiver regret of order T^(1−α/2) up to logarithmic factors for every 2/3 < α ≤ 1?

Consider a known finite single-receiver decision tree with chance nodes, perfect recall, receiver information sets and known terminal payoffs in [0,1] for both parties. Chance probabilities are fixed and unknown to both parties. Each round uses a fresh independent realization from the same chance law.

In each of T rounds the sender first commits to a direct signaling scheme. The sender sees the actual history and recommends an available action at each receiver decision. The receiver sees its information set and recommendation history. In the learning process the receiver follows the recommendations. The sender's observation for updating between rounds is the terminal node reached, with no observation of off-path chance outcomes.

For a scheme, let F and U be the expected sender and receiver payoffs under obedience with the true chance law. Let D be the largest expected receiver payoff from a policy that may stop following recommendations at a chosen recommendation history and then use a feasible continuation strategy without further signals. Obedience throughout is allowed. A scheme is persuasive if D = U. Let F* be the maximum F for a fixed persuasive scheme with known chance law.

For every fixed 2/3 < α ≤ 1, can a learner guarantee simultaneously, with probability at least 1−δ for every 0 < δ < 1, that the sum of F* − F over rounds is at most of order T^α and the sum of D − U is at most of order T^(1−α/2)? Allow logarithmic factors in T and 1/δ and factors depending on the fixed tree, uniformly over the unknown chance probabilities. Resolve the achievable rates without requiring a particular exploration schedule.

Source for attribution — Martino Bernasconi, Matteo Castiglioni, Alberto Marchesi, Nicola Gatti and Francesco Trovò, Sequential Information Design (NeurIPS 2022), §§2–5 and §7 after Theorem 6, PDF p. 9 (https://arxiv.org/pdf/2209.03927#page=9).

## Scope

Only statistical achievability for the interval (2/3,1] requested. Cover arbitrary finite perfect-recall single-receiver trees, unknown laws with zeros, and the exact sender comparator on a single simultaneous high probability event using only terminal labels. Include the actual extensive-form model, reduction, probability law, stopping and counterfactual deviation payoffs. Exact optimization is permitted. No lower bound or efficiency claim. Constants may differ from this working argument if justified.
