# CS-H-CI-0040 · Measurement error and ATE minimax risk

[Boundless Research, causal catalog A26](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0040.json) asks for matching bounds without validation. The question leaves the error mechanism, design class and loss unspecified. The proposed statement makes those choices explicit and shows why a noise budget alone cannot specify a vanishing rate.

Each of n independent observations is a triple of proxy, treatment and outcome. The latter two are binary. Under consistency and conditional exchangeability given the true covariate, the standardized contrast is the ATE. Each conditional joint table admits this interpretation by drawing the potential outcomes with the two arm-specific conditional success probabilities independently of treatment given the covariate. Both arm probabilities are at least 1/4. Risk is mean squared error. A single estimator must work uniformly and the lower bound applies to every estimator. The budget r bounds the mean squared proxy error divided by latent variance.

* Mis uses a fair binary covariate and an unknown independent bit flip with probability e. The ratio is 4e. For 0 ≤ r ≤ 1 the rate is r² + 1/n, including the clean endpoint. Estimators see no paired validation data and are not given e.
* Coarse allows four distinct real covariate values with arbitrary probabilities and a deterministic proxy taking values ±1. For every positive budget, even one shrinking with n, the minimax rate is constant. The class can be enlarged by any additional bounded experiments on the observed alphabet. The lower bound is witnessed inside the coarsening subclass itself. The upper bound also covers all such additions. No positive floor at zero budget is asserted.

The second result uses covariates V + tU with independent fair signs, proxy V and arbitrarily small t. Two tables yield identical observations and ATEs separated by 1/6. This explains the role of the class assumptions. Neither result assumes classical independent Gaussian errors or addresses continuous treatment attenuation.

Background cited by the catalog includes [Shu and Yi](https://doi.org/10.1002/sim.8073). The two model choices and rate claims are proposed here.

Bin Huang (@benny108) · ORCID 0009-0003-6759-8393. OpenAI Codex assisted with derivation, formalization and checks.
