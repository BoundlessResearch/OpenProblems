# Does Vertex Cut Discovery admit a polynomial kernel parameterized by $k+b$?

## Question

Given a simple graph $G$, distinct non-adjacent vertices $s,t$ ($st \notin E(G)$), a set $S$ of $k \ge 0$ token positions, and a budget $b \ge 0$, can $S$ be transformed by at most $b$ token slides (moving a token along an edge to an unoccupied vertex) into an $s$-$t$ vertex cut, i.e. a set $C \subseteq V(G) \setminus \{s, t\}$ such that every $s$-$t$ path contains a vertex of $C$? Does this problem (`VCut-D`) admit a polynomial kernel when parameterized by $k+b$?

## Known

Grobler, Maaz, Mouawad, Nishimura, Ramamoorthi, and Siebertz ("Kernelization Complexity of Solution Discovery Problems", `arXiv:2409.17250v1`, September 2024; ISAAC 2024, `LIPIcs.ISAAC.2024.36`), Section 1, state verbatim: *"In addition, it remains open whether VCut-D parameterized by k+b admits a polynomial kernel or whether Mat-D parameterized by b admits polynomial kernels on restricted classes of graphs."* Their Section 9 shows that `VCut-D` has no polynomial kernel in $k$ alone unless $\mathrm{NP} \subseteq \mathrm{coNP}/\mathrm{poly}$ (via an OR-cross-composition from Rainbow Matching).

Grobler, Maaz, Megow, Mouawad, Ramamoorthi, Schmand, and Siebertz ("Solution discovery via reconfiguration for problems in P", `arXiv:2311.13478`, ICALP 2024) introduced the problem, showing $\mathrm{W}[1]$-hardness in $b$ on $2$-degenerate bipartite graphs and fixed-parameter tractability in $k$ (note that while their Section 6 text omits $\setminus \{s,t\}$ when defining an $s$-$t$ vertex cut, their Theorem 6.3 proof requires $s, t \notin C$, allowing tokens to slide over $s$ and $t$ without stopping on them). The solution-discovery framework goes back to Fellows et al. (ECAI 2023). Related site entries: `CS-F-ALG-0106` (Feedback Vertex Set Discovery), `CS-F-GRPH-0555`. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Kernelization Complexity of Solution Discovery Problems (arXiv:2409.17250)](https://arxiv.org/abs/2409.17250)
- [Kernelization Complexity of Solution Discovery Problems (ISAAC 2024, LIPIcs.ISAAC.2024.36)](https://doi.org/10.4230/LIPIcs.ISAAC.2024.36)
- [Solution discovery via reconfiguration for problems in P (ICALP 2024, arXiv:2311.13478)](https://arxiv.org/abs/2311.13478)
