# Is there a constant-factor approximation for multi-agent multi-action combinatorial contracts with XOS rewards?

## Question

In the multi-agent multi-action combinatorial contract model, a principal offers each of $n$ agents a linear contract $\alpha_i\in[0,1]$ with $\sum_i\alpha_i\le1$; each agent chooses a subset of its actions, incurring costs, and the realized reward is a monotone XOS function $f$ of the chosen actions accessed via value and demand oracles. Is there a constant $C\ge1$ and a polynomial-time algorithm that outputs a linear contract admitting a pure Nash equilibrium whose principal utility is within a factor $C$ of the optimum over all linear contracts and their pure Nash equilibria?

## Known

Michal Feldman et al., the survey "Combinatorial Contracts" (arXiv:2510.15065, October 2025), state in Section 5.5 "A central open question is whether the positive results for submodular rewards extend to XOS." For submodular rewards Dütting et al. (2025) show every equilibrium is an $O(1)$-approximation, computable with value and demand oracles; the XOS case is open. This is distinct from CS-J-MECH-0096 (single-agent $(1-\varepsilon)$-approximation of the best linear contract). No resolution was found; the OpenAI release and the Valency list do not claim it.

## Sources

- [Combinatorial Contracts (survey)](https://arxiv.org/abs/2510.15065)
