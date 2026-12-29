# CS-H-CI-0045 — finite-support specialization

Bin Huang (@benny108), assisted by OpenAI Codex.

[CTR-2](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0045.json)
asks for valid inference under contamination and the fraction at which
bias exceeds sampling error. This is a partial result for a sample mean
of orthogonal, doubly robust scores, conditional on independently trained
fits. It leaves refitting on contaminated training records and general
unbounded score spaces open.

## Reading the theorem

S is the finite set of possible records, including all possible outliers.
Z indexes covariate-action cells. The two clean moment identities in
calibrated express conditional mean regression and the Riesz representation
of a linear functional. The proof derives the clean bias as the product
remainder, shows either correct fit suffices, and computes the exact
quadratic bias along every simultaneous perturbation at truth.

For binary treatment with consistency, exchangeability given X and
overlap, set z = (X,A) and let the direct functional return the difference
between predicted responses at treatment and control for X. Then h is
the signed inverse propensity weight and the target is the average effect.
A fixed policy selects its assigned action instead. A stratum contrast
can be normalized by known positive stratum mass, or evaluated in a
sample drawn within that stratum. These examples use the same score.

## Threshold and interval

Breakdown means that at least one contaminating distribution makes absolute
bias exceed the standard error of the score mean under the clean law.
The two inequalities in the equivalence avoid division by zero, including
when the score is constant. A strict inequality excludes ties. The target
is a population sensitivity threshold, potentially unknown in practice.

The interval uses a supplied upper bound on absolute clean bias, the full
score range, and the contamination probability below one. The paper
explains how a contamination upper bound also suffices. Confidence is
fixed-time and conditional on frozen fits. The validation and proof
files adapt finite product moment arguments from my CS-H-CI-0072 work.

## Sources

[Chernozhukov, Newey and Singh](https://arxiv.org/abs/1802.08667)
develop regression correction by Riesz representers.
[Wang and Ramdas](https://proceedings.mlr.press/v206/wang23p.html)
study robust sequential inference. [Lee et al.](https://arxiv.org/abs/2507.17439)
study robust causal inference under contamination.
