# Unconditional ATE risk · CS-H-CI-0018

Bin Huang (@benny108) · ORCID 0009-0003-6759-8393. OpenAI Codex assisted with derivation, writing and verification.

[Boundless Research B1](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0018.json) asks for sharp finite-sample constants in a random design. [Armstrong and Kolesár](https://arxiv.org/abs/1712.04594) provide background on conditional optimality.

## An exact variational threshold

The first clause formalizes a model class indexed by an arbitrary type. Each index specifies a covariate law, strictly positive probabilities for both arms, and two conditional response distributions on a common finite alphabet with values in [0,1]. Under consistency and exchangeability given covariates the standardized contrast is the ATE. Sample probabilities integrate over all random designs, treatments and responses. The estimator can use the whole observed sample.

The equivalence states that a risk ceiling is achievable uniformly exactly when every finite prior on the model class has Bayes risk at most that ceiling. The posterior mean is computed by finite sums, with zero on null cells. Hence for nonempty classes the sharp constant is the supremum of explicit finite-prior risks. No maximizing prior is required. The proof restricts the separating argument to the compact cube of bounded estimates, extracts a finite subcover, separates its convex upper risk set and proves posterior optimality against unrestricted estimates. The argument adapts the author's earlier finite-game separation code for CS-J-FAIR-0043.

## A closed-form benchmark

The second and third clauses treat balanced randomization in the population, with independent draws and [0,1] outcomes. The signed response Z=(2A−1)(2Y−1) has mean equal to ATE under randomization. The estimator sum(Z)/(n+√n) has risk E[Z²]/(1+√n)². A binary response subfamily attains the worst-case constant 1/(1+√n)² for every n ≥ 1. The lower bound uses a derivative crossing argument on the finite likelihood. The shrinkage rule is a classical bounded-mean construction.

These results concern finite observed alphabets. They do not settle unrestricted continuous designs. The source does not fix an outcome range or model class. The closed form concerns the randomized benchmark only. The observational characterization can require optimization over arbitrarily many finite priors. It does not assert a universal numeric constant or a Gaussian efficiency result. This PR requests statement review only.
