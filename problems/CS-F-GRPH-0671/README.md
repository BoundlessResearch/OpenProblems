# Recognition Complexity of k-Map Graphs for Fixed k >= 5

## Question

A finite graph $G = (V, E)$ is a **$k$-map graph** (for an integer $k \ge 1$) if it admits a map on the sphere $S^2$ assigning each vertex $v \in V$ a closed region $M(v)$ homeomorphic to a closed disk with pairwise disjoint interiors such that two vertices are adjacent iff the boundaries of their regions intersect, and at most $k$ regions meet at any point of $S^2$. Equivalently, $G$ is the half-square $W^2[V]$ of a planar bipartite witness graph $W = (V \cup I, A)$ whose intersection vertices $u \in I$ all have degree at most $k$. A $k$-map is **hole-free** if the union of all regions covers $S^2$.

For any fixed integer $k \ge 5$, what is the computational complexity of recognizing $k$-map graphs (and hole-free $k$-map graphs)—in particular, is there a polynomial-time recognition algorithm for $k$-map graphs for every fixed $k \ge 5$?

## Known

From the source abstract (arXiv:2206.14898):

> "A map graph is a graph admitting a representation in which vertices are nations on a spherical map and edges are shared curve segments or points between nations."


- By Chen, Grigni, and Papadimitriou (2002), any $k$-map graph on $n_V$ vertices admits a compact planar bipartite witness with $O(n_V)$ vertices and edges, placing fixed-$k$ map graph recognition in $\mathbf{NP}$, and the maximum clique size in any $k$-map graph is $\lfloor 3k/2 \rfloor$.
- For $k \le 3$, $3$-map graphs coincide with planar graphs and are recognizable in linear time; for $k = 4$, both $4$-map graphs and hole-free $4$-map graphs are recognizable in $O(n^3)$ time (Chen–Grigni–Papadimitriou 2002, 2006; Brandenburg 2019, 2023).
- For general map graphs (unbounded $k$), Thorup (1998) outlined a polynomial-time recognition algorithm, but no complete proof has ever been published and Hanl (2026) exhibited explicit flaws in key steps of Thorup's local mapping reduction.
- Angelini, Bekos, Da Lozzo, Gronemann, Montecchiani, and Tappini (`arXiv:2206.14898v1`, SWAT 2022 / *Algorithmica* 2024) give a linear-time FPT algorithm parameterized by treewidth to recognize (hole-free) $k$-map graphs for any $k$, while confirming that polynomial-time recognition for fixed $k \ge 5$ (even $k = 5$, despite Brandenburg's 2-fan-crossing characterization) remains open.

## Sources

- Patrizio Angelini, Michael A. Bekos, Giordano Da Lozzo, Martin Gronemann, Fabrizio Montecchiani, and Alessandra Tappini (2022/2024), *Recognizing Map Graphs of Bounded Treewidth*, SWAT 2022 / *Algorithmica* 86(2):613–637 ([arXiv:2206.14898v1](https://arxiv.org/abs/2206.14898)), Abstract, Section 1, and Section 6.
- Zhi-Zhong Chen, Michelangelo Grigni, and Christos H. Papadimitriou (2002), *Map Graphs*, *Journal of the ACM* 49(2):127–138 ([arXiv:cs/9910013](https://arxiv.org/abs/cs/9910013)).
- Franz J. Brandenburg (2019), *Characterizing 5-Map Graphs by 2-Fan-Crossing Graphs*, WG 2019 ([arXiv:1903.01291](https://arxiv.org/abs/1903.01291)).
- Matthias Hanl (2026), *On Recognizing Map Graphs*, Master Thesis, University of Passau ([PDF](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/rutter/abschlussarbeiten/2026-MA_Matthias_Hanl.pdf)).
