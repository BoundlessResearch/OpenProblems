# Sharp transfer bounds for group fairness

[Fair OP-C4](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0008.json)
asks for matching lower bounds for the transfer results of
[Chen, Raab, Wang and Liu](https://arxiv.org/abs/2206.00129), in
particular Theorems 4.1, 4.3 and 5.2. We consider fixed predictors,
finite input spaces and one absolute gap per pair of groups.

## Covariate shift

Within a group let P be the source distribution. The target has mass
P(i) w(i). The variance of w under P is at most B. The predicted
positive probability f and the probability y of evaluation-stratum
membership are fixed given the input. Prediction uses randomness
independent of the label given the input. For demographic parity
take y=1. For equal opportunity take y to be the positive-label
probability, for example membership in the relevant-document stratum.

The stratum has source mass m>0 and positive target mass. Its source
selection rate p lies in (0,1). For q in [0,1], inside is equivalent to

    B ≥ m (q-p)² / [p(1-p) + (1-m)(q-p)²].

The first clause proves necessity. The second proves sufficiency on
every fixed source with binary y and f. The weight depends only on
the observed input through three cells. This does not require moving
the label conditional on the input. At m=1 it recovers the factor
√(B p(1-p)) with clipping at the probability boundaries. The cases
p=0,1 have constant conditional rate by absolute continuity and are
excluded from the division formula.

For two groups sharing m, p=1/2 and variance budget B, spread asks
which gaps g are attained by shifting the same three-cell source in
two different ways. The exact condition is m g² ≤ B(1+(1-m)g²).
This includes saturation at one and yields min(1,√B) for m=1.
The first clause rules out a larger gap even for randomized scores,
by applying the same necessary inequality in each group.

## Label shift

For fixed true and false positive rates a,b, prevalence x gives
selection probability x a+(1-x)b. The radii u,v bound the absolute
changes of group prevalence. The statement proves the two-group
transfer inequality and attains min(1,u+v)|a-b| from equal source
prevalences and common class kernels. Boundary prevalences are allowed
for selection probabilities. For the equalized-odds identities both
class masses must be positive. The two conditional gaps then depend
only on the class kernels.

Bin Huang (@benny108). OpenAI Codex assisted with derivation,
formalization, verification and writing.
