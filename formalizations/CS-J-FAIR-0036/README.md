# Fair OP-C7 · Reward parity in preference optimization

Bin Huang (@benny108), assisted by OpenAI Codex in modeling, derivation, implementation, verification and drafting.

The [catalogue question](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0036.json) asks for an optimal response under group reward constraints and a KL versus fairness curve for DPO-style objectives. This statement specifies the population KL-regularized reward problem behind [DPO](https://arxiv.org/abs/2305.18290). It concerns the response distribution given rewards. It does not assume that arbitrary rewards can be identified from pairwise labels or that a particular neural network realizes the solution.

## Model

There are n prompts, m possible replies per prompt and g ≥ 2 groups. The prompt probabilities, group weights and reference response probabilities are strictly positive and normalized. Each group has its own real reward table on a common scale. A policy is a shared stochastic matrix with nonnegative entries, including zeros. The group rewards are expectations under the prompt distribution and this matrix. Only the prompt is visible to the policy.

All ordered group reward differences are bounded above by ε. Equivalently every ordered difference plus ε is nonnegative. An optional lower bound on aggregate reward avoids satisfying parity solely through reduced utility. With no floor, its unused constraint contributes zero. The KL expression has the continuous zero-mass convention.

For positive η, maximizing η times aggregate reward minus KL gives the regularized response with KL coefficient 1/η after rescaling. At η = 0 the negative optimal value gives the least KL cost of the tolerance, with or without an imposed utility floor.

## Claims

- For every real threshold a, there is a feasible policy attaining objective at least a if and only if every nonnegative price vector gives a dual value at least a. The dual uses explicit log partition functions, with no policy optimization inside it. Infeasibility corresponds to dual values unbounded below.
- Whenever feasible, the optimum is attained by a unique response policy.
- Optimality of a feasible response is equivalent to arbitrarily small KL divergence to the price-adjusted Gibbs policy plus the price-weighted slacks. This includes optima on the boundary of the simplex, where finite optimal prices may fail to exist.

## Related work

[Ouyang et al.](https://aclanthology.org/2025.acl-long.163/) study reward fairness. [Ramesh et al.](https://arxiv.org/abs/2405.20304) study group-robust preference optimization. The Gibbs representation and constrained alignment duality build on established methods including [Huang et al.](https://arxiv.org/abs/2405.19544) and [Latham and Moharrami, §4.2](https://arxiv.org/abs/2604.00200). The latter use Slater's condition in their dual analysis. Here the threshold and certificate statements explicitly include exact parity, inconsistent requirements and nonattainment of the dual infimum. The supporting work is a formal treatment of this model and makes no priority claim for entropy duality.
