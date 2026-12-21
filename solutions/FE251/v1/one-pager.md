# Can a nonlinear rule beat linear forecast extremization?

**No. One fixed multiplier attains the best uniform guarantee.**

A forecaster combines the opinions of at least three experts. Each expert reports the expected value of the same outcome under their own information. The forecaster knows the prior mean and sees the reports in order. The signal structure is unknown.

When everyone saw one news story, averaging the forecasts makes sense. When they saw independent pieces of evidence, averaging can move too little. Could a rule use the pattern of agreement to tell which situation it faces?

The performance measure is the reduction in mean squared error relative to the prior. The benchmark observes all the underlying signals, even information lost when experts turn those signals into numbers. Under **projective substitutes**, giving the same extra expert to two groups cannot increase the first group’s squared error in predicting the second group’s forecast.

For this class, some multiplier $d$ fixed before observing the reports is optimal. Write $\mu$ for the prior and $\bar x$ for the average report. The rule is

$$
\mu+d(\bar x-\mu).
$$

### Why agreement cannot buy a better guarantee

For any single information structure, the improvement of the rule is quadratic in $d$. A proposed guarantee therefore leaves an interval of acceptable multipliers, or a constraint independent of $d$ when the average never moves.

Suppose two intervals miss each other. Suitable weights on the two forecasting problems make every multiplier fall short on average. But simply choosing one of the two problems by lottery might reveal the choice through the reports. A nonlinear rule could exploit that clue.

The proof combines the inner products of the forecasts instead. It symmetrizes expert identities and realizes this geometry through a new system of individual signals. A reflection preserves every reported number while reversing the error of the fitted linear forecast. Conditional on the entire vector of reports, that error has mean zero. No other rule based on those reports can lower squared error.

Thus a uniform guarantee achievable by any measurable rule must give compatible intervals. They share a common multiplier, and the best rate is attained. The conclusion is about worst-case performance. If the signal structure were known, a more tailored rule might win on that structure.

[Eric Neyman and Tim Roughgarden, §4.4](https://arxiv.org/pdf/2111.03153#page=20) · [Information model, §2](https://arxiv.org/pdf/2111.03153#page=5) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Review](review/decision.md)

FE251 · Lean checked · Human review pending
