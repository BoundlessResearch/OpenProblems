# Is there a polynomial-time algorithm to decide whether a conjunctive query with partition constraints is PC-free-connex?

## Question

A conjunctive query with partition constraints is a pair $(Q,\Gamma)$ where $Q$ is a conjunctive query and $\Gamma$ is a set of partition constraints, each of the form $\mathcal{Z}\to_d \mathbf{Y}$ (one block $\mathbf{Z}\in\mathcal{Z}$ of a partition functionally determines the variables $\mathbf{Y}$). For a choice of one block $\mathbf{Z}_\gamma\in\mathcal{Z}$ from each constraint $\gamma\in\Gamma$, let $\Delta_\Gamma$ be the induced set of functional dependencies $\{\mathbf{Z}_\gamma\to\mathbf{Y}_\gamma\}$ and $Q^{\Delta}$ the FD-extension of $Q$ under them. The pair $(Q,\Gamma)$ is PC-free-connex if, for every such choice, $(Q,\Delta_\Gamma)$ is FD-free-connex (i.e. $Q^{\Delta}$ is free-connex acyclic). PC-free-connexity separates linear-time-enumerable instances from hard ones in the dichotomy of Deeds et al. Is there a polynomial-time algorithm that, given $(Q,\Gamma)$, decides whether it is PC-free-connex?

## Known

Deeds, Merkl, Paul-Pena, Seshadhri and Surianarayanan (arXiv:2612.07381v1, 4 Dec 2026) establish a complete fine-grained linear-time enumeration dichotomy for conjunctive queries with partition constraints, with PC-free-connexity (their Definition 19) as the structural boundary. Plain acyclicity and free-connexity are recognizable in linear time, but the authors write in the Conclusion (§7): "we do not know of any polynomial-time algorithm for determining if $(Q,\Gamma)$ is PC-free-connex." The difficulty is the universal quantification over the choices of a block from each partition constraint. This is distinct from the dynamic free-connex update-exponent question (site entry CS-E-DB-0040). No 2025–2026 resolution is recorded (arXiv/web searches for "PC-free-connex", "free-connex partition constraints recognition"); arXiv:2601.04757 concerns plain free-connex acyclic queries only.

## Sources

- [Lower Bounds and Linear-Time Dichotomies for Conjunctive Queries with Functional Dependencies and Partition Constraints](https://arxiv.org/abs/2612.07381)
