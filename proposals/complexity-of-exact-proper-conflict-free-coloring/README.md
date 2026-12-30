# Complexity of Exact Proper Conflict-Free Coloring on Convex Bipartite Graphs

## Question

A **proper conflict-free (PCF) $k$-coloring** of a finite simple undirected graph $G = (V, E)$ is a proper vertex coloring $c : V \to \{0, \dots, k - 1\}$ such that every non-isolated vertex $v \in V$ has at least one neighbor $w \in N_G(v)$ whose color $c(w)$ occurs uniquely in $N_G(v)$. A bipartite graph $G = (X, Y; E)$ is **convex over $X$** if $X$ admits a linear ordering $(x_1, \dots, x_p)$ such that for every $y \in Y$, the neighborhood $N_G(y)$ forms a contiguous interval in $(x_1, \dots, x_p)$.

Given a convex bipartite graph $G$ and an integer $k$ as part of the input, deciding whether $\chi_{\mathrm{pcf}}(G) \le k$ currently admits an $n^{O(\log n)}$ exact algorithm, leaving its true complexity class open.

**Open Problem (`arXiv:2611.03906v1`, Section 6, Question 4):** Can exact proper conflict-free $k$-coloring on convex bipartite graphs (when $k$ is part of the input) be solved in polynomial time ($\mathrm{P}$), or is the problem $\mathrm{NP}$-hard?

## Known

- On **biconvex graphs** (where both sides admit consecutive-neighborhood orderings) and bipartite permutation graphs, Santra (`arXiv:2611.03906v1`, Section 5.1) proved the sharp upper bound $\chi_{\mathrm{pcf}}(G) \le 5$ and gave direct polynomial-time exact algorithms ($O(n^{33})$ for biconvex and $O(n^{17})$ for bipartite permutation graphs).
- On **convex bipartite graphs**, no constant upper bound suffices: Santra (`arXiv:2611.03906v1`, Theorems 5.7–5.8 & Section 5.2) proved that $\chi_{\mathrm{pcf}}(G) \le \lceil \log_2(|X|+1) \rceil + 3 \le \lceil \log_2(n+1) \rceil + 3$ (sharp up to additive constants via $G_r$ and nested dyadic graphs), and combining this $O(\log n)$ color bound with the Gonzalez–Mann (2024) algorithm yields an exact $n^{O(\log n)}$-time algorithm.
- On the larger class of **chordal bipartite graphs** (bipartite with no induced cycle of length $\ge 6$), Santra (`arXiv:2611.08534v1`, Nov 4, 2026, Theorem 2) proved that PCF $k$-colorability is $\mathrm{NP}$-complete for every fixed $k \ge 4$, whereas the complexity on convex bipartite graphs remains open between $\mathrm{P}$ and $\mathrm{NP}$-hard.

In the primary source ([arXiv:2611.03906](https://arxiv.org/abs/2611.03906)), the authors state verbatim: "A proper conflict-free coloring is a proper vertex coloring in which every non-isolated vertex has a neighbor whose color appears exactly once in its open neighborhood."

## Sources

- Kamal Santra, "Proper Conflict-Free Coloring on Structured Graph Classes: Bounds, Exact Algorithms, and Hardness", [arXiv:2611.03906v1](https://arxiv.org/abs/2611.03906), Nov 2, 2026, Sections 2, 5.2, and 6.
- Kamal Santra, "Proper Conflict-Free Coloring of Undirected Path, Chordal Bipartite, and Strongly Chordal Graphs", [arXiv:2611.08534v1](https://arxiv.org/abs/2611.08534), Nov 4, 2026, Section 4.
