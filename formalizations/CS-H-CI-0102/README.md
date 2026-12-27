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

This proposal addresses the catalog's restricted-alternative question through a finite orientation class. The parametric residual-rate discussion in the catalog concerns a different restriction. No population inference or experimental result is claimed.
