# CS-H-CI-0044 — partial result for the binary case

This is a partial specialization. It leaves general covariate, treatment
and outcome domains open. The binary model permits a finite-sample
analysis of all three targets without smoothness or tail assumptions.

Bin Huang (@benny108), assisted by OpenAI Codex.

[Catalogue CTR-1](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0044.json)
asks how corruption affects three causal functionals with estimated
nuisances. The model is iid Huber contamination of whole records.
The number of contaminated observations is random. This formulation
does not cover adaptive replacement of a fixed number of records.

## Clean targets

An observation is ((covariate, treatment), outcome), all binary.
Under consistency and conditional exchangeability the clean conditional
means identify the potential response means within covariate strata.
Conversely every table with positive covariate-treatment masses admits
a causal realization. Conditional on the covariate, take two independent
potential responses with the cell means and assign treatment independently
of them with the specified propensity.

The population factor is the unknown clean covariate mass. For ATE,
sum the signed conditional means with this factor. For CATE at a given
covariate, keep just its contrast and turn population weighting off.
For a fixed policy, weight the response means of the chosen actions
by clean covariate mass. Empty empirical cells use zero. Clean cells
are positive because their joint probabilities are at least κ.

## Quantifiers

For each target the upper estimator works without knowing ε or κ.
The lower bound permits knowledge of both parameters. The worst MSE
has order min(1,1/(nκ)) + min(1,(ε/κ)²). The first term follows from a
rare-cell response perturbation. The second uses identical contaminated
laws with distinct clean effects. For fixed κ the usual sampling and
contamination terms survive estimation of the unknown response means
and covariate weights. The theorem is for finite strata and bounded
responses. It concerns evaluating a fixed policy, not optimizing it.

## Sources

[Chen, Gao and Ren](https://arxiv.org/abs/1511.04144) develop general
Huber minimax theory. [Harada and Fujisawa](https://arxiv.org/abs/2106.13946)
study outlier-resistant treatment-effect estimators. The supporting
proof adapts finite-product, frequency and testing lemmas from my
CS-H-CI-0097 work.
