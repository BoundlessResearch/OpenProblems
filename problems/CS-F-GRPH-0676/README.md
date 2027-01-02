# Exact Computational Complexity of Eternal Vertex Cover on Halin and Bounded-Treewidth Graphs

## Question

Determine the exact computational complexity of deciding $\mathrm{evc}(G) \le k$ for Halin graphs and, more generally, for graphs of bounded treewidth $w$ (for each fixed $w \ge 2$, determine whether the problem lies in P, XP, FPT parameterized by $w$, or is NP-hard / PSPACE-hard). In addition, for Halin graphs, determine whether the $\frac{4}{3}\,\mathrm{mvc}(G)$ upper bound of **Theorem 4.1** is tight or whether the worst-case ratio $\sup_{G \text{ Halin}} \mathrm{evc}(G)/\mathrm{mvc}(G)$ equals $5/4$ or an intermediate constant.

## Known

Let $G = (V, E)$ be a finite simple undirected graph, and let $\mathrm{mvc}(G)$ denote the cardinality of a minimum vertex cover of $G$. In the Eternal Vertex Cover (EVC) game with $k$ guards, a defender chooses an initial configuration of $k$ guards on $V$; in each round, an attacker chooses an edge $uv \in E$, and the defender responds by moving each guard in parallel either to an adjacent vertex or keeping it stationary so that at least one guard traverses $uv$. A graph $G$ is $k$-defendable if the defender can survive every infinite sequence of edge attacks, and the eternal vertex cover number $\mathrm{evc}(G)$ is the minimum such $k$ (Klostermeyer and Mynhardt 2009). Every graph satisfies $\mathrm{mvc}(G) \le \mathrm{evc}(G) \le 2\,\mathrm{mvc}(G)$, with both extremes tight; deciding $\mathrm{evc}(G) \le k$ is NP-hard even on bipartite graphs (Babu et al. 2022) and APX-hard in general, whereas it is polynomial-time solvable on chordal graphs (Babu et al. 2021).

In `arXiv:2612.38653v1`, Babu, Ghosal, and Simoes establish tight structural and algorithmic results for Hamiltonian and Halin graphs (3-connected planar Hamiltonian graphs of treewidth 3 formed from a tree with no degree-2 vertices and a cycle connecting its leaves):
- **Theorems 2.1, 3.1, and 3.2**: Every Hamiltonian graph $G$ has a two-configuration eternal vertex cover class $\{S^{*}, \sigma(S^{*})\}$ of size at most $\frac{3}{2}\,\mathrm{mvc}(G)$, and this bound is tight on an infinite family of Hamiltonian graphs $G_{k}$ with treewidth $\mathrm{tw}(G_{k}) = \mathrm{pw}(G_{k}) = 3$ (**Lemmas 4-5**).
- **Theorems 3.3 and 3.4**: Computing $\mathrm{evc}(G)$ is NP-hard and inherits the approximation hardness of Minimum Vertex Cover on general Hamiltonian graphs, while bounded-treewidth Hamiltonian graphs allow a linear-time $\frac{3}{2}$-approximation.
- **Theorem 4.1**: Every Halin graph $G$ has a linear-time computable two-configuration eternal vertex cover class of size at most $\frac{4}{3}\,\mathrm{mvc}(G)$ (improving the $\frac{3}{2}\,\mathrm{mvc}(G)$ bound of Babu, Ghosal, and Simoes, SOFSEM 2027), while a 7-vertex Halin graph (**Figure 3**) attains $\mathrm{evc}(G)/\mathrm{mvc}(G) = 5/4$.
- **Theorem 4.2**: There is an infinite family of Halin graphs on $4k + 1$ vertices with $\mathrm{evc}(G_{k}) = 2k + 2$ in which every optimal defense strategy requires $\Omega(|V(G_{k})|)$ (at least $k$) distinct configurations, ruling out constant-configuration optimal defenses.

Primary source open-problem quote: > "The exact complexity status of the eternal vertex cover problem for Halin graphs and more generally for bounded treewidth graphs still remains open."

## Sources

- [Guarding Hamiltonian Graphs Eternally: Tight Bounds and Hardness (arXiv:2612.38653)](https://arxiv.org/abs/2612.38653)
