# Cyclomatic-Normalized Spanning Tree Lower Bound for Bounded-Degree Connected Graphs

## Question

Let $G = (V, E)$ be a connected graph on $n \ge 1$ vertices with maximum degree at most $d > 3$, and let $\mu(G) = |E| - n + 1$ denote its cyclomatic number and $\tau(G)$ its number of spanning trees. Does $\tau(G)$ always satisfy the cyclomatic-normalized lower bound
$$\tau(G)^d \ge (d + 1)^{2(|E| - n + 1)},$$
equivalently $\beta(G) := \tau(G)^{1/\mu(G)} \ge (d + 1)^{2/d}$ whenever $\mu(G) > 0$?

## Known

Robson (*Generating spanning trees to improve exponential algorithm bounds*, arXiv:0902.2166, 2009, Section 2, Conjecture 1) introduced the cyclomatic-normalized base $\beta(G) = SP(G)^{1/\mu(G)}$ (writing $SP(G) = \tau(G)$) and conjectured $\beta_d = (d+1)^{2/d}$ for all $d > 3$, alongside a refined degree-sum variant in Section 3.2 (Conjecture 2) and computational bounds in Section 4 (Table 2, $d \le 11$).

Note that the earlier batch formalization accidentally inverted Robson's inequality into an upper bound $\tau(G)^{d+1} \le ((d+1)^{d-1})^n$, which is refuted on $K_{4,4}$ ($n = 8$, $|E| = 16$, $d = 4$, $\tau(K_{4,4}) = 4096$, giving $4096^5 > 625^6$), whereas Robson's true cyclomatic-number lower bound holds on $K_{4,4}$ ($4^{24} > 5^{18}$).

In related progress on vertex-normalized (Alon's) spanning tree bases, Sereni and Yilma (November 2024, *Electron. J. Combin.* 31(4)) proved $\liminf \tau(G)^{1/n} = 75^{1/5}$ for $4$-regular graphs, leaving Robson's cyclomatic-number lower bound open.

From the abstract of arXiv:0902.2166: "We conjecture that $\beta_d$ is achieved by the complete graph $K_{d+1}$ but we have not proved this for any $d$ greater than 3."

## Lean statement

Re-formalized faithfully from Robson's paper in `TC1075.lean` as `DriveCurated.Batch204.TC1075.RobsonSpanningTreeBaseConjecture` over Mathlib `v4.36.0` (`SimpleGraph (Fin n)`), defining `vertexDegree`, `IsGraphConnected`, `unorderedEdges`, `IsSpanningTreeEdges`, and `spanningTreeCount`, together with three proved sanity theorems (`robson_bound_tree`, `unorderedEdges_bot`, `spanningTreeCount_one`).

## Sources

- [Generating spanning trees to improve exponential algorithm bounds (Robson, 2009)](https://arxiv.org/abs/0902.2166)
- Sereni and Yilma, *Electron. J. Combin.* 31(4), November 2024 (vertex-normalized $4$-regular spanning tree base).
