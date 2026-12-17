# Independent model sessions and machine checks

## Statement · statement-referee

ACCEPT

**Economic argument.** The counterexample is correct. Uniform sampling over the 15 nonempty menus gives deterministic rank probabilities \((8,4,2,1)/15\). Uniform randomization over the six rankings placing \(a\) first therefore generates the specified marginal.

Since \(a\) attains its maximum possible choice probability, every positively weighted ranking must place it first. On any common axis, at least one other alternative is nonadjacent to \(a\). Single-peakedness prevents that alternative from ranking second, bounding its choice probability by \(2/15<7/45\). This rules out every axis, including one chosen after observing the data.

The robustness argument also holds. For each \(x\neq a\), the perturbed pairwise marginal is
\[
(1-\varepsilon)\frac{31}{45}+\frac{\varepsilon}{2}
>\frac23
\quad\text{whenever}\quad 0<\varepsilon<\frac2{17}.
\]
Thus \(\delta=2/17\) works.

**Economic bridge.** The conclusion concerns strict random preferences drawn independently of menus. The constructed unrestricted rationalization establishes consistency directly, including under the weaker interpretation of consistency as feasibility of a menu-choice coupling.

**Lean challenge.** The definitions faithfully encode finite strict rankings, linear axes, independent draws, utility-maximizing choice, and the equivalent no-valley characterization of strict single-peakedness. The existential axis precedes the support restriction, correctly requiring a shared axis.

The theorem is substantive and non-vacuous. It requires explicit probability normalization, consistency, rationalization, impossibility across all axes, and a genuinely positive robustness interval with full-support ranking distributions. No assumption embeds the desired impossibility.

The supplied `sorry` leaves formal verification outstanding, but the proposed statement is mathematically correct and directly resolves the question.

## Economic · economic-referee

ACCEPT

The economic interpretation is correct. Rankings are drawn independently of menus, and choice maximizes a strict preference. The no-valley condition correctly characterizes strict single-peakedness on a linear axis.

**Original counterexample.** The uniform distribution over six rankings placing \(a\) first establishes unrestricted consistency. The maximal marginal \(8/15\) forces every supported ranking to place \(a\) first. Every axis has a nonneighbor of \(a\), whose marginal cannot exceed \(2/15<7/45\). This independently disproves universal rationalizability with full-support menus.

**Perturbed counterexamples.** For every \(0<\varepsilon<2/17\), the unrestricted ranking distribution has full support. Each pair involving \(a\) has combined marginal
\[
\frac{31}{45}-\frac{17}{90}\varepsilon>\frac23.
\]
Yet every axis contains a nonadjacent such pair, which single-peakedness bounds by \(2/3\). These independently disprove the universal claim even with full-support unrestricted preferences.

**Formal bridge.** The theorem correctly permits dataset-dependent axes while requiring one shared axis across all positively weighted rankings. Its negation excludes every candidate axis and every rationalizing distribution. The checked proof uses the stronger pairwise argument for both constructions, which fully supports the informal conclusion without requiring formalization of the separate maximality argument.

## Mathematical · mathematical-referee

ACCEPT

The report and checked declaration correctly disprove universal common-axis rationalizability under the stated independent-draw, strict-ranking model.

**Original counterexample.** The deterministic rank probabilities are correctly calculated. The six rankings placing \(a\) first generate the specified marginal. Every rationalization must place \(a\) first almost surely, and every axis leaves some alternative nonadjacent to \(a\). Its probability is consequently at most \(2/15<7/45\).

**Perturbed counterexamples.** These independently disprove the universal claim while additionally establishing robustness and full-support unrestricted rationalizability. For any nonadjacent pair, single-peakedness bounds its combined marginal by \(2/3\). The perturbed marginal exceeds this bound by
\[
\frac{2-17\varepsilon}{90}>0
\]
whenever \(0<\varepsilon<2/17\). The chosen witness \(\delta=2/17\) is therefore valid and nonvacuous.

**Declaration integrity.** The checked theorem matches the target exactly. The definitions faithfully encode independent draws, normalized distributions, strict rankings, and one dataset-dependent axis shared across positive-probability rankings. The no-valley characterization is appropriate. The formal proof legitimately uses the stronger pair bound for both constructions.

No mathematical gap, hidden substantive assumption, or declaration weakening is apparent. The supplied proof contains no `sorry` or explicit additional axioms, although the output of `#print axioms resolution` is absent.

## Didactic · teaching-referee

ACCEPT

Both the teaching page and paper accurately represent the Lean result.

- **Witness:** The menu probabilities, choice shares, deterministic position scores, and six-ranking `topLaw` match the formal definitions and proof.
- **Impossibility:** The nonadjacent-pair bound of \(2/3\) and the contradiction from \(31/45>2/3\) faithfully capture `pair_bound` and `no_axis`. Both texts correctly exclude every common axis and every rationalization supported on that axis.
- **Robustness:** The perturbation interval \(0<\varepsilon<2/17\), full-support claim, and excess \((2-17\varepsilon)/90\) are correct. The paper accurately distinguishes the existential theorem statement from its explicit proof witness.
- **Scope:** Both texts appropriately avoid claims of minimality, general characterization, or sharpness.

One minor clarity improvement for the teaching page is to use \(s(r(i))+s(r(k))\) for the deterministic bound and reserve \(\lambda(i)+\lambda(k)\) for the averaged inequality. The paper already makes this distinction clearly.

No substantive mathematical or formal discrepancies.

## Compile · local-split-comparator

Isolated Lean elaboration (compiled_only)

## Replay · local-split-comparator

Isolated replay in local/frontierecon-comparator@sha256:2fdf68e4f0d5d7e194877c67a281a515979c876b9ece20b6420c5539de7206fe