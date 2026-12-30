# Tight Lower Bound for the Minimum Spanning Tree Cycle Intersection Number

## Question

Let $G = (V, E)$ be a finite connected simple graph of order $n = |V| \ge 2$ with cyclomatic number $\nu = |E| - n + 1$. Any spanning tree $T$ of $G$ induces a fundamental cycle basis consisting of the unique cycle in $T \cup \{e\}$ for each non-tree edge $e \in E(G) \setminus E(T)$, and two distinct fundamental cycles intersect if and only if their unique $T$-paths between the endpoints of their generating non-tree edges share at least one tree edge in $E(T)$. The cycle intersection number $\cap_G(T)$ counts unordered pairs $\{e_1, e_2\}$ of distinct non-tree edges whose fundamental cycles intersect, and $\cap(G) = \min_T \cap_G(T)$. Writing the Euclidean division $2\nu = q(n - 1) + r$ with $0 \le r < n - 1$, must every spanning tree $T$ of $G$ satisfy
$$(n - 1)\binom{q}{2} + qr \le \cap_G(T)?$$

## Known

- Dubinsky, Chao, Massri, and Taubin (`arXiv:2404.17428v1`, April 2024) introduced the minimum spanning tree cycle intersection lower bound problem, established structural results and weaker bounds (Corollary 18), and stated $(n - 1)\binom{q}{2} + qr \le \cap_G(T)$ as an open conjecture (Abstract, Conjecture 17, and Conclusion).
- Because multiple tree edges shared by the same pair of fundamental cycles $\{e_1, e_2\}$ contribute only $1$ (not one per shared tree edge) to the cycle intersection count $\cap_G(T)$, convexity bounds from total fundamental-cycle tree-edge incidences do not directly yield the conjectured lower bound.

In the primary source ([arXiv:2404.17428](https://arxiv.org/abs/2404.17428)), the authors state verbatim: "In the second part, based on some experimental results and a new observation, we conjecture the following improved tight lower bound: $$(n-1) \binom{q}{2} + q \ r\leq \cap(G),$$ where $2 \nu = q (n-1) + r$ is the integer division of $2 \nu$ and $n-1$."

## Sources

- Manuel Dubinsky, Kun-Mao Chao, César Massri, and Gabriel Taubin, *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*, [`arXiv:2404.17428v1`](https://arxiv.org/abs/2404.17428), April 2024 (Abstract, Conjecture 17, Corollary 18, and Conclusion).
