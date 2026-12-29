# CS-H-CI-0035 — transport rates in a finite randomized trial

Bin Huang (@benny108), assisted by OpenAI Codex.

[G6](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0035.json)
asks how identification under transport translates into estimation rates.
This partial result assumes a known source law p and known nonnegative
density ratios r, so the target masses are p times r. The source trial
assigns each arm with probability one half. Arm-specific binary outcome
means conditional on stratum are shared by the source and target.
The subgroup is prespecified.

## Claims

A one-parameter family of directions gives a feasible tuning rule for
every positive sample size. The same vector controls estimator bias and
the separation of two testing alternatives. For any tuned vector the
squared mass bounds minimax mean squared error up to universal constants.
A second target with pointwise comparable ratios inherits explicit
lower and upper factors. Repeated comparisons multiply those factors.

For subgroup mass a, the theorem separately proves an estimator and a
lower bound for every estimator at scale min(1,1/(n a)). The model
does not cover arbitrary transport graphs, learned subgroup selection,
unknown ratios or estimation of the source distribution.

## Sources

[Robertson et al.](https://arxiv.org/abs/2110.00107) study trial extension
to target subgroups. [Ma et al.](https://arxiv.org/abs/2101.07781) establish
related minimax results in finite-arm off-policy evaluation. The proof
reuses finite product moment and overlap lemmas from my CS-H-CI-0078 work.
