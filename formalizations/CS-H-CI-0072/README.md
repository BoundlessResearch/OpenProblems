# CS-H-CI-0072

Bin Huang (@benny108), assisted by OpenAI Codex.

[Catalogue F1](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0072.json)
asks for estimation rates and inference. The data consist of n iid
pairs, with one binary response from each exposure stratum. The joint
law of the pair is unrestricted subject to both marginal risks lying
in [1/4,3/4]. The target population gives the strata equal weight.
The theorem includes equal risks and both association directions.
It excludes rare events and estimated exposure weights.

## Targets

The none case is the conventional E-value based on the larger of
the two reciprocal observed risk ratios. The two some cases use
[Sjölander (2024), Eq. (7)](https://doi.org/10.1515/jci-2023-0019).
Multiplying the capped factors through by their respective risks
gives the min terms. Each endpoint uses its own supplied bias factor.
The conventional E-value may differ from inversion of a capped bound.
See [VanderWeele et al.](https://doi.org/10.1515/jci-2018-0007)
for the distinction between inference for the E-value itself and
the E-value of a confidence limit.

## Inference

The sharp endpoints have minimax squared risk of order 1/n. The
conventional E-value has order 1/√n when the class includes the null.
The honest predicate controls both MSE and coverage for a single
target. The covers event gives a joint rectangle for the two raw
marginal frequencies around the population risks. The paper derives
simultaneous target intervals by projecting this rectangle.
The supporting proof adapts finite product, empirical frequency and
testing lemmas from the contributor's CS-H-CI-0073 work.
