# Marginal distribution and quantile treatment effects

Bin Huang (@benny108) · ORCID 0009-0003-6759-8393. OpenAI Codex assisted with derivation, writing and verification.

[Boundless Research A16](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0007.json) asks about unconditional contrasts. Take n independent draws per arm from two marginal laws with arbitrary finite support. Random sampling from the two potential-outcome marginals is the identifying design. There is no conditioning on covariates.

## Distributional treatment effect (DTE)

Use the treated CDF minus the control CDF. The empirical contrast has mean squared error at most 32/n for every threshold selected after seeing both samples. For each law the empirical and true curves have only finitely many jumps, so a selector can attain the largest absolute error. This gives an expected squared sup-norm bound. The proof pairs each sample with an independent copy, exchanges observations using independent signs, and bounds the squared maximum of signed threshold sums. The bound does not grow with the support size. At threshold zero a binary treated law and a control fixed at one give a lower bound 1/(128n) against every estimator. The constants are not claimed optimal.

## Quantile treatment effect (QTE)

Use the difference of left quantiles on [0,1]. At every level a strictly between zero and one, the exact minimax squared risk is one when arbitrary atoms are allowed. For binary outcomes let p and q be the arm probabilities of zero. Taking p up to a from below while q=a gives contrast +1. Exchanging arms gives −1. The two sample laws have the same limit. For any estimator the two limiting risks average to at least one. The zero estimate attains the bound. The lower clause uses a uniform ceiling because the supremum need not be attained.

Thus there is no interior level transition in this class. This result does not cover regular density classes or imply that every fixed distribution is hard. The distributional rate is classical. See [Massart on the DKW inequality](https://doi.org/10.1214/aop/1176990746) and [Firpo on QTE estimation](https://doi.org/10.1111/j.1468-0262.2007.00738.x) for context.
