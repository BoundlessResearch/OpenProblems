# Does Vertex Cut Discovery admit a polynomial kernel parameterized by $k+b$?

## Question

Given a simple graph $G$, distinct vertices $s,t$, a set $S$ of $k$ token positions and a budget $b$, can $S$ be transformed by at most $b$ token slides (moving a token along an edge to an unoccupied vertex) into an $s$-$t$ vertex cut, i.e. a set $C\subseteq V(G)$ such that every $s$-$t$ path contains a vertex of $C$? Does this problem (VCut-D) admit a polynomial kernel when parameterized by $k+b$?

## Known

Grobler, Maaz, Mouawad, Nishimura, Ramamoorthi and Siebertz, "Kernelization Complexity of Solution Discovery Problems" (arXiv:2409.17250v1, "2024-09-25"), Section 1, quoted verbatim: "In addition, it remains open whether VCut-D parameterized by k+b admits a polynomial kernel or whether Mat-D parameterized by b admits polynomial kernels on restricted classes of graphs." Their Section 9 shows that VCut-D has no polynomial kernel in $k$ unless NP $\subseteq$ coNP/poly (an or-cross-composition from Rainbow Matching). Grobler, Maaz, Megow, Mouawad, Ramamoorthi, Schmand and Siebertz, "Solution discovery via reconfiguration for problems in P" (arXiv:2311.13478) defined the problem (an $s$-$t$ vertex cut may contain $s$ or $t$), showed W[1]-hardness in $b$ on 2-degenerate bipartite graphs and fixed-parameter tractability in $k$. The framework goes back to Fellows et al. (ECAI 2023). Related site entries: CS-F-ALG-0106 (Feedback Vertex Set Discovery), CS-F-GRPH-0555. arXiv queries ("solution discovery" with kernel; ti:"solution discovery") and a web search in December 2026 found no resolution.

## Sources

- [Kernelization Complexity of Solution Discovery Problems](https://arxiv.org/abs/2409.17250)
- [Solution discovery via reconfiguration for problems in P](https://arxiv.org/abs/2311.13478)
