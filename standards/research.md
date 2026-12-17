# From open question to manuscript

[Standards](README.md)

## Problem card

1. State the problem in one sentence with explicit quantifiers. Define agents, feasible deviations, timing, information and equilibrium where relevant. State what would count as a disproof.
2. For literature questions, give a primary source with authors, date, persistent link and page or theorem locator. Separate the authors’ exact question from our interpretation. Explain any changed assumptions.
3. Explain the economic stakes and why the closest theorem falls short. Specify the unresolved parameter range and distinguish partial results from a full answer.
4. Attach the literature record and its date. Use “no resolution located as of [date]” only after a documented search. Flag uncertain leads for follow-up.

**Example.** For a theorem covering link costs above twice the population, the boundary at exactly twice the population still needs checking. The problem card should also say whether players can replace all their purchases in one deviation.

## Catalog metadata

For a problem card, record the origin, field, subfield, topic, impact and difficulty. Distinguish an earlier model from later conjectures about it.

- **Origin** is Literature for public questions. Link at least one source and describe each source’s role. A later survey may document a question without being the first statement. For a FrontierEcon original, record the formulation date in the problem card. Use an empty sources list when there is no originating paper and cite related work in the literature record.
- **Taxonomy** follows field → subfield → topic. Reuse existing terms where possible.
- **Impact** estimates how widely the answer matters. Focused concerns a specific model, Broad affects a research area, and Foundational addresses a central question across settings.
- **Difficulty** concerns discovering a solution to the original question. Moderate suggests a short construction, Hard requires several interacting steps, and Very hard requires a general method or sharp bounds.
- **Tier** records the research shortlist. Keep it independent of model scores, proof status and editorial ratings. Explain both assessments in one sentence each.

## Literature and priority record

1. Log the reviewer, date, databases, search terms, alternate names and citation trails. Search later versions, preprints, author pages, workshop materials and public AI proof archives alongside published work.
2. For each close result, record a link, version, exact passage, hypothesis differences, conclusion and disposition. Read the relevant proof when an abstract leaves the scope ambiguous.
3. Actively try to disqualify the candidate. Check whether a stronger theorem, equivalent formulation or existing counterexample already resolves it. Preserve contradictory evidence and inaccessible sources.
4. Close with a dated recommendation to list, narrow, hold or retire. Explain what evidence would change that decision. Refresh before any priority claim.

**Stop** if an unresolved close match could settle the stated question. Hold the novelty claim while allowing technical review to continue.

## Manuscript and PDF

1. **Abstract.** Aim for 100–150 words. Give the question, exact contribution, mechanism and most important qualification. Avoid unexplained symbols, promotional adjectives and priority claims unsupported by the record.
2. **Introduction.** Explain the economic puzzle, closest antecedent and precise advance. Show why the natural argument fails before outlining the proof.
3. **Model and statement.** Define objects before use. State quantifiers, domains, timing, information, regularity and the equilibrium concept. Make clear which primitives are shared across constructions.
4. **Argument.** State the role of each lemma. Expose the pivotal implication and justify existence, admissibility and boundary cases. For a counterexample, verify every hypothesis of the claim being refuted.
5. **Checks.** Separate exact inequalities from numerical illustration. Supply code, inputs and precision bounds for computational steps. Give a path from each headline theorem to its appendix or formal counterpart.
6. **Interpretation.** Return to the economic consequence. Give one nearby question the theorem leaves unanswered. Include limitations, bibliography, contribution statement, version and correction history.
7. **Production.** Compare the PDF and source line by line at the theorem and critical equations. Check page numbers, cross-references, fonts, tables and selectable text at normal zoom.

**Stop** for a missing implication, changed quantifier, simulation presented as proof or essential assumption hidden in an appendix. In FE189, three scalar roots alone do not establish three equilibria. The realization and optimality arguments belong in the proof.
