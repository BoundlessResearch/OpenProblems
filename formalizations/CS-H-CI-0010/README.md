# Finite-sample survival contrasts under declining observation probabilities

Bin Huang (@benny108) · ORCID 0009-0003-6759-8393. OpenAI Codex assisted with derivation, writing and verification.

[Boundless Research A21](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0010.json) asks for matching bounds under censoring. For background on inverse-probability-of-censoring weighting (IPCW), see [Satten and Datta](https://pmc.ncbi.nlm.nih.gov/articles/PMC5568678/).

## Experiment

Independent draws come from a finite population law with equal treatment probabilities. Under random assignment and consistency, arm contrasts are causal. At horizon 1 the three treated-minus-control estimands are restricted mean survival time, survival probability and cumulative incidence of the designated cause. The complete scores are min(T,1), the indicator T>1 and the indicator of a designated event by 1. The two cause labels distinguish that event from competing events.

Only treatment, min(T,C,1) and the optional cause are observed. An event at a tie takes priority. A record is complete when C ≥ min(T,1). The known observation probability G evaluated at treatment and min(T,1) is at least r, with 0 < r ≤ 1. Calibration against all functions of the full path encodes this conditional probability. Independent censoring within arm suffices. We do not estimate G.

## Results

For each contrast, squared minimax risk lies between min(1,1/(nr))/512 and 4 min(1,1/(nr)). The upper estimator uses zero for nr ≤ 1 and otherwise averages the signed, inverse-weighted complete scores. The lower construction fixes the same observation mechanism for both populations. C takes values 0 and 1, with probability r at 1. The event occurs at 1/2 or after the horizon. Only the treated event probability varies. The proof first marginalizes hidden outcomes, then bounds the affinity of the observed product laws. This gives a lower bound even for estimators that know the constant observation probability.

The unsigned IPCW weight has mean one and variance E[1/G] − 1. Its exact worst-case variance is 1/r − 1, attained by the same censoring mechanism. This quantity differs from the estimation risk of the arm contrast.

This PR requests formalization review only. The result concerns known observation probabilities and finite support. It does not establish rates for estimated censoring models.
