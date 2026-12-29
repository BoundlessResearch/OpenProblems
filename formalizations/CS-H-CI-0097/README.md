# CS-H-CI-0097

Bin Huang (@benny108), assisted by OpenAI Codex.

[Catalogue F11](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0097.json)
asks about sharpness, shrinkage and estimation. This proposal addresses
two models without an instrument. It assumes binary treatment X, binary
potential outcomes, consistency Y = Y(X), unrestricted treatment
confounding and known overall sampling probability r. Both observed
outcomes have positive mass. It does not cover all six designs in the
catalogue background or unknown sampling probabilities.

## Reading the statement

The pair (Y,D) with D indicating X ≠ Y recovers X. The completion bit C
equals Y(1) for untreated records and 1 − Y(0) for treated records.
Thus (Y,D,C) encodes the full type and Y(1) − Y(0) = C − D.
The selected and missing pair laws are p and q. The functions u and v
give their conditional probabilities of C = 1. Mixing the completed
tables with weights r and 1 − r defines the population. At r = 1 the
second table has zero weight.

When pureY is true, the conditional type distribution given Y agrees
across selection strata, choosing common versions on null cells.
Conversely the mixture selects types within each outcome y with
probability r p_Y(y) / (r p_Y(y) + (1 − r) q_Y(y)). When false, selection
can depend on latent type, allowing arbitrary tables.

The set equality requires attainability of every intermediate effect.
The width identity holds at fixed p. The estimation target uses n iid
selected records with both outcome masses at least κ. One estimator pair
must control each endpoint's mean squared error uniformly. The last
clause bounds every such guarantee from below.

## Background

[Gabriel, Sachs and Sjölander, Result 1](https://arxiv.org/abs/2002.10519)
gives the outcome-only bounds. The accompanying proof studies
attainability and estimation, reusing finite product moment and overlap
arguments from the contributor's CS-H-CI-0060 work.
