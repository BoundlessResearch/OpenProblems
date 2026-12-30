# Computational Complexity of Maker-Maker Positional Games on Rank-3 Hypergraphs

## Question

A finite hypergraph $H = (V, E)$ has **rank $k$** if $|e| \le k$ for every hyperedge $e \in E$. In the **Maker-Maker positional game** on $H$, two players alternate picking previously unpicked vertices of $V$, and the first player to fill an entire hyperedge wins (with a draw if all vertices are claimed without either player filling an edge). By strategy stealing, optimal play yields either a first-player win or a draw. What is the computational complexity (e.g., $\mathrm{P}$ vs. $\mathrm{PSPACE}$-complete or intermediate classes) of deciding whether the first player has a winning strategy on hypergraphs of **rank $3$**?

**Open Problem (`LIPIcs.STACS.2026.40` / `arXiv:2504.14256v1`, Section 4 Conclusion):** *"Since Maker-Maker games of rank 2 are trivially solved in polynomial time, the case of rank 3 is the only one still open."*

## Known

- Maker-Maker games on hypergraphs of rank $2$ are trivially solvable in polynomial time, whereas Galliot and Sénizergues (`LIPIcs.STACS.2026.40` / `arXiv:2504.14256v1`, improving upon $6$-uniform $\mathrm{PSPACE}$-completeness) proved that deciding the winner of Maker-Maker games on hypergraphs of **rank $4$** is $\mathrm{PSPACE}$-complete via $(p, q) = (3, 2)$ achievement positional games.
- In subsequent work (`arXiv:2509.13819v3`, April 2026), Galliot strengthened the upper bound threshold to **$4$-uniform** hypergraphs (and the vertex-$C_4$ game) while reiterating in Section 6 that the complexity of Maker-Maker games on hypergraphs of rank $3$ remains open.
- As noted by Galliot and Sénizergues, the $(p,q)=(2,2)$ case of achievement positional games is tractable in $\mathrm{P}$ (whereas $(3,2)$ is $\mathrm{NP}$-hard and $(2,3)$ is $\mathrm{coNP}$-complete), obstructing direct gadget reductions from achievement games to rank-$3$ Maker-Maker games.

In the primary source ([arXiv:2504.14256](https://arxiv.org/abs/2504.14256)), the authors state verbatim: "We show that deciding whether the blue player has a winning strategy as the first player is PSPACE-complete even with blue edges of size 2 or 3 and pairwise disjoint red edges of size 2."

## Sources

- Florian Galliot and Jonas Sénizergues, "Maker-Maker Games of Rank 4 Are PSPACE-Complete", *43rd International Symposium on Theoretical Aspects of Computer Science (STACS 2026)*, LIPIcs Vol. 364, pp. 40:1–40:18, [doi:10.4230/LIPIcs.STACS.2026.40](https://doi.org/10.4230/LIPIcs.STACS.2026.40), Section 4; [arXiv:2504.14256v1](https://arxiv.org/abs/2504.14256).
- Florian Galliot, "4-uniform Maker-Breaker and Maker-Maker games are PSPACE-complete", [arXiv:2509.13819v3](https://arxiv.org/abs/2509.13819), April 2026, Section 1 and Section 6.
