# What is the optimal deterministic strategyproof approximation for public locations and private max versus average types?

## Question

Given public locations of finitely many agents and a public finite set of feasible sites in a common metric, choose exactly $k\ge2$ distinct sites, with at least $k$ available. Each agent privately knows one bit: her cost is either the largest distance to a chosen site or the arithmetic mean of those distances. The number of each type is unknown. The objective sums true individual costs.

Determine the smallest uniform approximation factor (as an infimum over deterministic rules) relative to the optimal size-$k$ selection across all instances and $k$. For every agent and every fixed report vector of the others, switching her reported type away from the truth must never reduce her true cost.

## Known

The source gives an upper bound $3-2/k$ and a lower bound of 1.186 for the private-type setting. An improved guarantee with access to population type frequencies uses information unavailable here.

The domain exposes the entire geometry, yet strategic heterogeneity persists because the same set is evaluated by two different distance objectives. A lower bound must exploit the incentives across type profiles while keeping the geometry fixed.

## Sources

- [Strategyproof Facility Location and Committee Selection with Mixed Max and Sum Agent Types](https://arxiv.org/abs/2606.26074), arXiv:2606.26074 (2026), private-type model and concluding discussion of its approximation gap.
