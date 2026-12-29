# CS-H-CI-0073

Bin Huang (@benny108), assisted by OpenAI Codex.

[Catalogue F12](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0073.json)
asks about treatment misclassification with no validation sample.
This formulation treats binary outcomes with fair randomized assignment.
The known sensitivity parameter δ bounds the probability of a wrong
label. It ranges through 1, allowing arbitrary reporting errors.

## Observations and latent variables

The observed pair is (Y,W), outcome and reported treatment. The actual
treatment X is an independent fair draw relative to the potential
responses. The total treated mass is 1/2. If x is the treated mass in
the positive outcome row and h the outcome prevalence, randomization
gives the risk difference 2x − 2(h−x). Conversely each completed table
can be realized by drawing potential outcomes with the conditional
response margins given true treatment, randomizing independently and
drawing W conditionally on the observed outcome and true treatment.
No instrument or independence of errors is assumed.

Each row admits a pair of flows from observed labels to true labels.
Their combined cost across both rows must be at most δ. The theorem
identifies exactly which tables admit a completion and every possible
risk difference. The estimator sees only iid observed pairs. Its
guarantee holds for both endpoints, uniformly over compatible laws.

## Sources

[Wei et al.](https://doi.org/10.1177/09622802251338364) treat validation
data. [Ura](https://arxiv.org/abs/1511.04162) studies a local effect
with an instrument. The supporting proof reuses finite product,
empirical frequency and testing lemmas from my CS-H-CI-0097 work.
