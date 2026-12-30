# CS-H-CI-0012

Bin Huang (@benny108), assisted by OpenAI Codex.

[Catalogue A25](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0012.json)
asks how phase-one information and outcome-dependent validation affect
ATE estimation. We address binary fair randomization with a cheap
treatment proxy and costly verification of the true label. The model
allows differential proxy errors. It does not cover observational
designs with unknown propensity scores or missing confounders.

## Causal interpretation

Let X be an independent fair random assignment and Y the observed
binary potential response under X. Phase one records Y and a proxy
for X. The bit w encodes agreement of the proxy with Y, and e flags a
wrong proxy. Given Y, w recovers the proxy. Knowing e also recovers X.
The true agreement sign A is sign(w) times (1 − 2e).
Thus A = (2X − 1)(2Y − 1) and its mean equals the causal risk difference
by random assignment. The difference of the signed row sums equals
the mean of 2X − 1, which vanishes. Conversely any table satisfying
the row equality admits randomized realization. Take independent
potential responses with the conditional outcome margins given X,
assign a fair independent treatment, and generate the proxy from
its conditional law given X,Y.

## Design and target

The known error budget δ bounds the phase-one probability of e.
The data function integrates out e for unverified records.
Outcome-specific verification probabilities r ≥ b are known, with
r positive. Relabeling outcomes preserves squared error. For balanced
outcomes the overall validation fraction (r+b)/2 lies between r/2 and r.
For arbitrary prevalence the theorem uses the design probabilities.

The same estimator must work for every admissible table at fixed
n,r,b,δ. The second clause lower bounds every uniform guarantee.
The rate is 1/n + min(δ², δ/(nr)). The supporting proof uses a
proxy score with optional inverse-probability correction and two
families of randomized experiments. It reuses finite product variance
and testing lemmas from the contributor's CS-H-CI-0097 work.

[Harada and Taguri](https://arxiv.org/abs/2511.06808) study efficiency
of weighted treatment effects under two-phase sampling.
