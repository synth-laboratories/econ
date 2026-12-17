# Explaining a proof

[Standards](README.md) · [Example one-pager](examples/FE189.md) · [PDF](examples/FE189.pdf) · [FE189 technical note](../solutions/FE189/v1/summary.md)

## One-pager

Write for an economist who knows the field's basic tools and has never seen this paper. Assume no access to Lean, the manuscript or the tutor. Aim for 300–450 words, at most two displayed equations and one printed page at a comfortable size. Cut derivations before shrinking type. Use a figure only if it replaces more explanation than its caption requires.

| Row | A ready page lets a reader answer |
| --- | --- |
| 1. Setting | Who acts, with what information, when and toward what objective? |
| 2. Problem | What is quantified over? What exactly did the author show, and why would an economist care? |
| 3. Crux | Which plausible shortcut fails? What dependence, incentive or constraint defeats it? |
| 4. Idea | What does the key construction change or hold fixed? Can I explain why it could work without symbols? |
| 5. Detail | Which specific fact makes the idea rigorous? What is still needed to get from that fact to the theorem? |
| 6. Boundary | Which nearby claim remains unanswered? Where can I inspect the argument and its review status? |

**Stop** if the reader could mistake an example for a general characterization, a numerical observation for a proof, or formal verification for validation of the economic model.

**Edit by substitution.** Replace “A fixed-point argument yields multiplicity” with “The information returned by the network crosses the starting value three times. Each crossing still needs a stationary reporting process.” The second sentence names an obligation the reader can challenge.

**Cold read.** Hide the page and ask for a one-minute explanation. Then ask which inference fails if a key assumption changes. Record any hints the reader needed. A reviewer can check the prose alone, but should only report a successful reader test after observing one.

## Technical note

1. Define symbols locally, including units, timing and the conditioning set. Begin from a question the one-pager leaves unanswered.
2. Carry one hard step through in detail. Identify exactly where each important assumption enters. Distinguish identities, bounds and illustrative approximations.
3. Map omitted arguments to manuscript sections or Lean declarations. End with a testable implication or a counterexample to a tempting shortcut.

## Five-turn tutor

1. **Setting.** Ask the learner to reconstruct the actors, timing and information. Correct the first consequential misunderstanding.
2. **Problem.** Ask what would count as a solution. Check quantifiers and what must be held fixed.
3. **Crux.** Invite the obvious argument and ask where it fails. Use the learner's own account to choose one hint.
4. **Idea.** Ask for the construction in ordinary language. Request a prediction before revealing the next step.
5. **Detail.** Ask the learner to justify the fragile implication and connect it back to the economic claim. Correct any remaining gap explicitly.

Score each turn on whether it elicited evidence and responded to it. If the learner already covered a stage, credit the answer and spend the saved time on a gap. For the 1,500-word format, count the opening page and every tutor word shown, including hints and repeated material. Report the counting convention for math. Keep learner output and the assessment separate. Stop at budget and record unresolved gaps.

## Assessment and mastery

1. Prepare questions and a scoring key independently of the conversation. Cover each of the five stages. For every item specify the necessary inference, acceptable alternatives and one plausible wrong answer.
2. Include a **required unseen counterfactual**. Change one feature, ask what survives, what fails and why. The answer must locate a proof step and distinguish failure of an argument from falsity of its conclusion.
3. Present the whole assessment at once. Allow the one-pager and transcript. Withhold the key, additional hints and unassigned sources. Score each answer 0 for wrong or absent, 1 for partial and 2 for correct with justification.
4. Award mastery only with a justified answer at every stage and a 2 on the counterfactual. After remediation use a new variant. Record first attempt and retest separately. Keep exam percentage separate from mastery.

**Example of a grading distinction.** If an argument uses a negative coefficient and weights must now be nonnegative, “uniqueness follows” scores 0. “These profiles are excluded” scores 1. A full answer also explains that other admissible profiles could still coexist. This public example is unsuitable as a held-out exam item.
