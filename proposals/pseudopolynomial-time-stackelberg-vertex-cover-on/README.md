# Pseudopolynomial-Time Stackelberg Vertex Cover on Bounded-Treewidth Non-Bipartite Graphs

## Question

In the **Stackelberg Vertex Cover** problem, we are given an undirected graph $G = (V, E)$, a partition $V = P \cup F$ into priceable vertices $P$ and fixed-weight vertices $F$, and nonnegative integer weights $w : F \to \mathbb{Z}_{\ge 0}$. The leader chooses a pricing $p : P \to \mathbb{R}_{\ge 0} \cup \{\infty\}$, and the follower chooses a minimum-weight vertex cover $X \subseteq V$ under $w + p$ (in the optimistic model, preferring to include every $u \in P$ with $p(u) < \infty$ whenever tied). The leader's goal is to maximize revenue $\sum_{u \in P,\, p(u) < \infty} p(u)$.

Scheder and Tantow (`arXiv:2607.16078v2`, Section 6, Conclusion):

> **Indeed, it is an open question whether there is a pseudopolymial algorithm for non-bipartite graphs of small treewidth.**

## Known

- **Bipartite bounded-treewidth case (solved)**: Scheder and Tantow (`arXiv:2607.16078v2`, Theorems 3 and 7) develop combinatorial Split-and-Join dynamic programming algorithms using linear programming duality, solving Stackelberg Vertex Cover in pseudopolynomial time on bipartite graphs of bounded treewidth (and in polynomial time on paths and LCA trees, building on Eickhoff, Kauther, and Peis `arXiv:2307.06772v2`, SAGT 2023).
- **Non-bipartite obstruction**: In Section 5 and Figure 4 of `arXiv:2607.16078v2`, Scheder and Tantow exhibit a small non-bipartite instance (containing a triangle) where both optimal price integrality fails ($p = 1.5$) and splitting along a vertex separator $\{\pi_1, \pi_2, \pi_3\}$ strictly decreases optimal revenue ($\operatorname{opt}(G_1) + \operatorname{opt}(G_2) = 3 + 0 < 4.5 = \operatorname{opt}(G)$), breaking the bipartite Split-Join framework.
- **Complexity status**: Stackelberg Vertex Cover is weakly NP-complete already on trees (with one commitment, Section 6 / Appendix C of `arXiv:2607.16078v2`, citing Eickhoff, Kauther, and Peis), while parameterized/pseudopolynomial tractability on general non-bipartite bounded-treewidth graphs remains open through December 2026.

In the primary source ([arXiv:2607.16078](https://arxiv.org/abs/2607.16078)), the authors state verbatim: "An open question is the non-bipartite case as there is an explicit counterexample showing that the split-and-join technique does not work."

## Sources

- Dominik Scheder and Johannes Tantow, *Solving Stackelberg Vertex Cover on trees using split and join*, [`arXiv:2607.16078v2`](https://arxiv.org/abs/2607.16078) (October 2026; Section 2 and Section 6).
- Katharina Eickhoff, Lennart Kauther, and Britta Peis, *Stackelberg Vertex Cover on a Path*, SAGT 2023 / [`arXiv:2307.06772v2`](https://arxiv.org/abs/2307.06772) (September 2023).
