# CS-H-CI-0078 — sensitivity paths and estimation risk

Bin Huang (@benny108), assisted by OpenAI Codex.

[G1](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0078.json)
asks how sensitivity bounds change with the odds factor. This partial
specialization treats the upper nonresponse mean within one stratum.

## Identification

For ordered levels from one down to zero, let p enumerate the probabilities
of the top i levels among respondents. The weights w are successive level
gaps. The mean is the weighted sum of tails. The model bounds the relative
response odds by G and its reciprocal, expressed as mass inequalities on
intervals. This includes the individual levels by differencing adjacent
tails and using the implicit endpoints zero and one.

The upper tail map is attainable simultaneously. The statement gives its
two branches, the continuous endpoint path, the value at one and the exact
gap to one once all tails cross the switch. A zero tail stays zero. The
paper derives the one-sided slopes from the branch formulas.

## Estimation

Take z i to indicate membership in the top i levels of a record. The
empirical upper endpoint has squared risk at most min(1,G/n) for n iid
respondent records. The bound also holds for arbitrary bounded features.
Thresholds on the same observation need no independence. The binary case
includes every estimator in the lower bound and matches this rate up to
constants. This separates the population limit from uniform estimation
when G grows. Unknown propensity estimation, general treatment effects
and semiparametric efficiency are outside the result.

## Sources

See [Dorn and Guo](https://arxiv.org/abs/2102.04543) and
[Dorn, Guo and Kallus](https://arxiv.org/abs/2112.11449) for sharp
marginal sensitivity analysis. The proof adapts my CS-H-CI-0064 tail
construction and CS-H-CI-0044 finite product inequalities. The switch
analysis, weighted estimation bound and rare binary pair address G1.
