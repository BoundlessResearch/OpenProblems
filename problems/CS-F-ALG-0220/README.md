# Achieving 2^{O(k log k)} Treewidth Dependence for Uniquely Restricted Matching on General Graphs

## Question

A matching $M \subseteq E(G)$ in a simple undirected graph $G = (V, E)$ is a *uniquely restricted matching* ($\textsc{URM}$) if $M$ is the unique perfect matching in the subgraph $G[V(M)]$ induced by its matched vertices (equivalently, $G[V(M)]$ contains no $M$-alternating cycle). Given a general $n$-vertex graph $G$ of treewidth $k$ and an integer $\ell \ge 1$, the $\textsc{Uniquely Restricted Matching}$ problem asks whether $G$ admits a uniquely restricted matching of size at least $\ell$.

**Open Problem (`arXiv:2603.05406v2`, Section 6 and Section 7):** Can $\textsc{Uniquely Restricted Matching}$ (equivalently $\textsc{Alternating-Cycle-Free Matching}$, $\textsc{AC-FM}$) be solved in $2^{O(k \log k)} n^{O(1)}$ time on general graphs of treewidth $k$ (matching the ETH-tight bound on bipartite graphs), or does ETH rule out $2^{o(k^2)} n^{O(1)}$ time in the general-graph case?

## Known

From the source abstract (arXiv:2603.05406):

> "The Optimal Morse Matching (OMM) problem asks for a discrete gradient vector field on a simplicial complex that minimizes the number of critical simplices."


- Philip and Vågset (`arXiv:2603.05406v2`, SoCG 2026) resolved the parameterized complexity of $\textsc{Optimal Morse Matching}$ ($\textsc{OMM}$) on bounded-treewidth complexes, proving an ETH-tight $2^{\Theta(k \log k)} n^{O(1)}$ bound, and showed that $\textsc{Alternating-Cycle-Free Matching}$ / $\textsc{URM}$ on bipartite graphs (including bipartite incidence graphs of 2-complexes of maximum degree $4$) is likewise solvable in $2^{O(k \log k)} n$ time with a matching $2^{o(k \log k)} n^{O(1)}$ ETH lower bound.
- On general (non-bipartite) graphs of treewidth $k$, the best known algorithm is the deterministic dynamic program of Chaudhary, Sau, and Zehavi (`arXiv:2508.12004v1`, LAGOS 2025, Theorem 3), which runs in $O(2^{k^2 / 2} n)$ time (`2^{O(k^2)} n^{O(1)}`).
- Whether the treewidth exponent $O(k^2)$ on general graphs can be improved to $O(k \log k)$ (or whether a $2^{o(k^2)} n^{O(1)}$ lower bound holds under ETH) remains open.

## Sources

- Geevarghese Philip and Erlend Raa Vågset, "ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes", [arXiv:2603.05406v2](https://arxiv.org/abs/2603.05406), Jun 2026 (SoCG 2026), Sections 1, 6, and 7.
- Juhi Chaudhary, Ignasi Sau, and Meirav Zehavi, "A Parameterized Perspective on Uniquely Restricted Matchings", [arXiv:2508.12004v1](https://arxiv.org/abs/2508.12004), Aug 2025 (LAGOS 2025), Theorem 3.
