# What is the complexity of individually rational partitioning with symmetric friend-oriented preferences and one recluse?

## Question

Each unordered agent pair is labelled friends, enemies or neutral. Each agent compares coalitions containing her by first maximizing her number of friends and then minimizing her number of enemies. Exactly one agent has no friends but at least one enemy. Given $1\le k\le n$, decide if there is a partition into exactly $k$ nonempty coalitions in which each agent weakly prefers her coalition to being alone. No other size restrictions apply. Is the decision problem polynomial-time solvable or NP-complete?

## Known

A coalition is acceptable to a member if it contains a friend or contains no enemy of that member. With no recluses the symmetric case has a constructive polynomial algorithm. Theorem 2 shows hardness already at two friendless agents under symmetry. Theorem 9 drops symmetry and thus does not settle this gap.

Isolating the unique recluse can remove a seat from the coalition budget. For the remaining agents a partition may split friendship components, so certifying that they can all remain individually rational is the key feasibility issue.

## Sources

- [Individual Rationality in Constrained Hedonic Games: Friends, Enemies, and Neutrals](https://arxiv.org/abs/2608.14461), arXiv:2608.14461 (2026), Section 4.3 following Theorems 8 and 9.
