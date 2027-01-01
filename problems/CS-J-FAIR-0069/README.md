# Existence and Constructive Complexity of EFX Allocations for Four or More Distinct Additive Valuation Types

## Question

Consider the indivisible fair division problem with $n$ agents and a finite set $M$ of $m$ indivisible goods, where each agent $i$ has an additive valuation function $v_i : 2^M \to \mathbb{R}_{\ge 0}$ drawn from at most $k$ distinct valuation types $\{u_1, \dots, u_k\}$. A complete allocation $(X_1, \dots, X_n)$ partitioning $M$ is envy-free up to any good (EFX) if for every pair of agents $(i, j)$ and every good $g \in X_j$, $v_i(X_i) \ge v_i(X_j \setminus \{g\})$. Prakash HV, Ghosal, Nimbhorkar, and Varma (arXiv:2410.13580v3, EC 2025) prove that complete EFX allocations always exist for any number of agents $n$ when $k \le 3$ distinct additive valuation types are present, generalizing both the $n=3$ agent and $k=2$ type theorems. Resolve the next frontier at $k = 4$ (and general $k \ge 4$): (1) prove or disprove that a complete EFX allocation exists for every instance with $n$ agents and $k = 4$ distinct additive valuation types (even before resolving arbitrary $n$ unrestricted valuations); and (2) if EFX exists for $k = 4$, determine whether an EFX allocation can be computed in polynomial time or classify its total-search complexity within $\mathsf{PLS}$ / $\mathsf{PPAD}$.

## Known

Envy-freeness up to any good (EFX) is the central open existence problem in discrete fair division, governing equitable resource, compute-cluster, and scientific-instrument allocation. Prakash HV et al. (arXiv:2410.13580v3, EC 2025) establish EFX existence for arbitrary agent counts with at most three additive valuation types, leaving the four-type boundary and its constructive complexity completely open.

## Sources

- [EFX Exists for Three Types of Agents (arXiv:2410.13580)](https://arxiv.org/abs/2410.13580)
