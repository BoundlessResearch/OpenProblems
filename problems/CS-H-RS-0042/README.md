# Asymptotic Distributional Limits for Generalized Debiased Lasso Under Sub-Gaussian Proportional-Growth Designs

## Question

Consider high-dimensional linear regression $y = X \beta^* + w$ in the proportional growth regime where the sample size $n$ and dimension $p$ diverge with $p/n \to \delta \in (0, \infty)$, the rows of $X$ are independent sub-Gaussian vectors with well-conditioned covariance $\Sigma$ (not necessarily Gaussian or isotropic), and $\hat{\beta}$ is the generalized debiased Lasso estimator with single-column perturbation stability studied by Liu (arXiv:2405.03063v3, Bernoulli). While Liu establishes asymptotic accuracy of the single-column perturbation approximation for all but a vanishing fraction of coordinates under sub-Gaussian designs, sharp distributional convergence for the debiased coordinates remains unresolved beyond Gaussian or stronger structural regimes. Prove or refute exact asymptotic Gaussianity (and characterize the exact asymptotic variance and Berry-Esseen rate) of the generalized debiased Lasso coordinates under general well-conditioned sub-Gaussian designs in the proportional regime, enabling finite-sample valid confidence intervals and exact Type-I error control for conditional randomization tests and local knockoff filters.

## Known

Robust high-dimensional inference and resampling-based variable selection (conditional randomization tests and knockoffs) underpin reproducible discovery in genomics, neuroimaging, and scientific ML under non-Gaussian covariates. Liu (arXiv:2405.03063v3, Jun 2026) proves leave-one-column stability under sub-Gaussian designs while explicitly leaving comparable distributional limits such as asymptotic Gaussianity open.

As stated in the primary source: "In contrast, establishing comparable distributional limits (e.g., Gaussianity) under similar assumptions remains open."

## Sources

- [Stability of a Generalized Debiased Lasso with Applications to Resampling-Based Variable Selection (arXiv:2405.03063)](https://arxiv.org/abs/2405.03063)
