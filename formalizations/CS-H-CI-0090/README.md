# CS-H-CI-0090 — minimizing worst-case expected validation width

Bin Huang (@benny108), assisted by OpenAI Codex.

[C12](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0090.json)
asks for phase-two inclusion probabilities that minimize causal bound width.
This partial specialization conditions on a finite phase-one cohort.
The target is a weighted average treatment effect with binary treatment.
Each record has a factual response and a missing potential response.

## Assumptions

Validation reveals a hidden stratum. The range of the missing outcome
for each possible stratum is supplied before design. Strata can differ
freely across records and outcomes can vary independently within ranges.
The prior endpoints are extrema over strata. The sharp width measures
the distance between attainable extremes even when intermediate values
are missing. The budget constrains expected cost. A single draw can cost
more than the budget. The latent vector precedes randomization.

## Result

The theorem directly bounds differences between any two compatible
effects and supplies a pair attaining equality. Averaging over any finite
sampling lottery requires only the marginal inclusion probabilities.
A common worst vector picks a widest residual range for each record.
Guaranteed weighted reductions divided by costs determine a threshold.
A shared coin implements ties, and a matching dual bound certifies the
exact minimax expected width. The final inequality controls excess width
by the sum of absolute errors in estimated gains.

Coupled stratum restrictions, learned counterfactual ranges with uncertain
coverage, and hard per-draw budgets are outside the statement.

## Sources

[Beresteanu and Manski](https://faculty.wcas.northwestern.edu/cfm754/bounds_stata.pdf)
describe treatment-response bounds.
[Harada and Taguri](https://arxiv.org/abs/2511.06808) consider efficient
two-phase causal estimation. Here the loss is identification width.
The allocation proof uses standard fractional knapsack duality.
