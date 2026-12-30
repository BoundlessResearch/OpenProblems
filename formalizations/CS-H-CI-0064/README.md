# CS-H-CI-0064 — finite ordered outcomes and additive mean shifts

Bin Huang (@benny108), assisted by OpenAI Codex.

[C9](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0064.json)
asks for a mapping between delta adjustment and marginal sensitivity.
This partial specialization treats a conditional mean difference within
a stratum. It allows any finite number of outcome levels.

## Encoding

The index set enumerates cut points from highest to lowest. The vectors
p and q give increasing upper-tail probabilities for respondents and
nonrespondents. Adjoining 0 and 1, successive differences recover all
cell masses. The sum against adjacent level gaps w gives the difference
of means by telescoping. In an evaluation with missing human ratings,
the cut points could correspond to successive score levels.

Within a cell with respondent and nonrespondent masses x and y, Bayes'
rule gives response odds divided by marginal response odds equal to x/y
under positive overlap. The mass band also handles a cell absent from
both laws. The model enforces bands for every interval, equivalently for
individual cells since the constraints add.

## Scope and references

Both transformed tails are attainable simultaneously across thresholds
for their respective endpoint laws. Each intermediate shift is realized.
The least factor covering a feasible external interval minimizes width.
Width alone admits factor one. For nondegenerate observed scores, every
larger factor admits a law that exceeds the smaller upper endpoint with
the same respondent distribution and response rate.

This is population identification. The result does not estimate an
unrestricted missingness mechanism, handle general imputation links,
or settle the separate risk-ratio proposal in the catalogue.
See [Zhang et al.](https://arxiv.org/abs/2411.13829) on delta adjustment
and [Dorn and Guo](https://arxiv.org/abs/2102.04543) on sharp marginal
sensitivity bounds.
