# Constant-Round Nonparametric Calibrated Inverse Probability Weighting and Valid Variance Inference in Federated Learning with Incomplete Data

## Question

Construct a federated calibrated weighting and variance-estimation framework for incomplete data (and federated causal inference under heterogeneous site mechanisms) that supports flexible nonparametric or machine-learning propensity/weighting models (such as random forests or tree ensembles) while preserving multiply robust consistency, valid $\sqrt{n}$-asymptotic confidence-interval coverage, no individual-level data sharing, and $O(1)$ communication rounds without federated bootstrapping; or prove a communication-complexity lower bound showing that valid asymptotic variance inference for nonparametric calibrated IPW requires $\omega(1)$ rounds.

## Known

In multi-site federated estimation across $K$ sites with $n = \sum_{k=1}^{K} n^{(k)}$ total observations and site-heterogeneous missingness indicators $R^{(k)} \in \{0, 1\}$, Vazquez et al. (`arXiv:2605.20125v1`) formulate complete-case (CC) and inverse probability weighting (IPW) M-estimators without pooling individual participant data. When the oracle completeness probability depends on the outcome $Y$, the CC estimator is inconsistent, and the authors introduce federated calibrated IPW: sites share fitted finite-dimensional parametric nuisance vectors $\hat{\alpha}_1, \dots, \hat{\alpha}_J$ and compute local calibrated completeness probabilities $\pi^{\mathrm{cal}}(\cdot; \hat{\alpha}) = \hat{\tau}^{\top} \gamma(\cdot; \hat{\alpha})$ via least-squares projection onto the $J$ candidate propensity models. This achieves multiply robust site-level consistency (whenever at least one candidate model is correctly specified at site $k$) and valid asymptotic normality in $4$ communication rounds via a closed-form stacked sandwich variance estimator.

However, the closed-form stacked sandwich variance relies strictly on finite-dimensional parametric weighting models. Replacing parametric nuisance models with flexible nonparametric or machine-learning estimators (such as random forests) invalidates the parametric stacked Jacobian and forces federated bootstrapping, restoring high communication overhead.

Primary source open-problem quote: > "The main limitation of our M-estimation framework is its reliance on parametric models, which yield closed-form sandwich estimators; flexible weight models, like random forest, would require bootstrapping which then restores the communication burden. Extending calibrated weighting to such models, and to federated causal inference (Yin et al., 2025), remains open."

## Sources

- [Federated Learning with Incomplete Data: When to Use Complete Cases and When to Weight (arXiv:2605.20125)](https://arxiv.org/abs/2605.20125)
