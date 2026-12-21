# Does polynomial-time conjunctive-query resilience imply that its LP relaxation is integral (LP = ILP)?

## Question

For a Boolean conjunctive query $Q$ and a (bag or set) database $D$, the resilience problem $\mathrm{RES}(Q)$ asks for the minimum total multiplicity of tuples whose removal makes $Q$ false; it has a natural integer program $\mathrm{ILP}[\mathrm{RES}^*(Q,D)]$ (a $0/1$ hitting-set formulation over the witnesses of $Q$) with linear relaxation $\mathrm{LP}[\mathrm{RES}^*(Q,D)]$. Conjecture: if $\mathrm{RES}(Q)$ is solvable in PTIME (data complexity) under set or bag semantics, then $\mathrm{LP}[\mathrm{RES}^*(Q,D)] = \mathrm{ILP}[\mathrm{RES}^*(Q,D)]$ for every database $D$ under the same semantics. Is this true for all Boolean conjunctive queries?

## Known

Neha Makhija and Wolfgang Gatterbauer, "A Unified Approach for Resilience and Causal Responsibility with Integer Linear Programming (ILP) and LP Relaxations" (arXiv:2212.08898), state this as Conjecture 6.2 (p. 11): "If RES(Q) can be solved in PTIME under set/bag semantics, then LP[RES*(Q,D)]=ILP[RES*(Q,D)] for any database D under the same semantics." They establish it for self-join-free queries (where resilience has a known PTIME / NP-hardness dichotomy), but the general case allowing self-joins is left open. Related site entries on query resilience: CS-E-DB-0052 (set resilience of a fixed path query), CS-E-DB-0017 (resilience dichotomy over bag databases), CS-E-DB-0069 (self-join-free MDLog lower bound). arXiv and web searches in December 2026 found no resolution.

## Sources

- [A Unified Approach for Resilience and Causal Responsibility with Integer Linear Programming (ILP) and LP Relaxations](https://arxiv.org/abs/2212.08898)
