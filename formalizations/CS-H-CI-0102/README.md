# CS-H-CI-0102 · Testing representation sufficiency under randomized text assignment

Bin Huang (@benny108). OpenAI Codex assisted with design, drafting and Lean verification.

[Catalog TST-4](https://boundlessresearch.github.io/OpenProblems/brief/CS-H-CI-0102.txt) · [Text outcomes](https://arxiv.org/abs/2503.00725) · [Latent textual treatments](https://arxiv.org/abs/2602.15730) · [Gao et al. on exposure mappings](https://arxiv.org/abs/2605.09726)

## Observation model

Freeze a text representation before evaluation. Form n distinct representation strata, each containing two texts with the same representation. One fair independent coin per stratum selects a version for binary human adjudication. Potential labels are fixed. A test knows the panel and sees all selection bits and the selected labels. Within this panel a function of the representation alone reproduces every potential label exactly when both versions agree in every stratum.

This models a finite randomized audit with one label per stratum. Observing both labels, reusing strata for independent draws or allowing annotation noise changes the experiment. Exact collisions must be meaningful for the chosen features. A coarsened representation changes the null.

## Proposed target

The risk is worst-case rejection under sufficiency plus worst-case acceptance under violations. The two maxima are separate. For every positive randomization denominator d, a test entry is a rejection probability in units of 1/d. The bounds in Lean sum over all equally likely assignments and therefore scale probabilities by d times 2^n.

The unrestricted alternative allows any distinct potential label vectors. The proposed minimax risk is one. The restricted alternative requires disagreement in every stratum and allows any prespecified family S of orientation vectors. An orientation gives the labels under version zero. The proposed exact risk is |S|/2^n. For example, if all strata must change in a common unknown direction, the two allowed orientations give risk 2^(1−n). If every direction pattern is possible, maximal disagreement alone gives no improvement.

The assignment and observed label differ exactly at the orientation's one bits under the restricted model. Under each null the same comparison yields a uniform vector. The lower bound must also cover tests using the full assignment and label vectors. The statement includes both a universal lower bound and attainment.

This proposal addresses the catalog's restricted-alternative question through a finite orientation class. A separate stochastic restriction below connects to the catalog’s parametric rate. No population inference or experimental result is claimed.

## Random orientations and the parametric scale

A further target addresses a stochastic restriction. Before assigning versions, draw the orientation vector Z independently of assignment from a known law Q with nonnegative integer weights w and positive total W. Coordinates may be dependent. The null still permits any fixed label vector. The error criterion adds worst null rejection to alternative acceptance averaged over Q. The earlier set restriction instead takes the worst orientation in S.

Write N = 2^n. The proposed optimum is the overlap

    sum_z min(1/N, Q(z)).

Lean uses the common denominator d N W. The candidate test rejects when the observed orientation has weight at least W/N. The lower bound averages null rejection over every constant-across-versions panel, making the observed orientation uniform conditional on assignment. This step accounts for tests that also use assignment directly.

For illustration take independent coordinates with probability p = 1/2 + δ of a one, with rational p and δ positive. Then Q(z) = p^k (1-p)^(n-k) for k ones. Grouping the overlap by k gives an exact binomial expression. For n = 2 and p = 3/4 the four masses in sixteenths are 1, 3, 3 and 9. Their overlap with uniform is 11/16.

The following rate argument is an analytic consequence outside the Lean target. Under uniform U, the second moment of Q/U is (1+4δ²)^n by independence. Cauchy–Schwarz bounds total variation by 0.5 √((1+4δ²)^n − 1). Thus risk tends to one when nδ² tends to zero. Conversely thresholding the observed fraction of ones at 1/2 + δ/2 gives each error at most 1/(nδ²) by Chebyshev's inequality. Risk tends to zero when nδ² diverges. This recovers the inverse square root scale in this explicit model only.
