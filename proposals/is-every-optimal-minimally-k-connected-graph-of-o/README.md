# Is Every Optimal Minimally k-Connected Graph of Order at Least 2k + 1 Degree-Partitioned Bipartite for k >= 3?

## Question

For a finite simple graph $G$ of order $n$ and distinct vertices $u, v \in V(G)$, let $\kappa_G(u, v)$ be the maximum number of pairwise internally vertex-disjoint simple $u$–$v$ paths in $G$, and define the *average connectivity* of $G$ by
$$\overline{\kappa}(G) := \frac{1}{\binom{n}{2}} \sum_{\{u, v\} \subseteq V(G)} \kappa_G(u, v).$$
For $k \ge 1$, a graph $G$ is *minimally $k$-connected* if its vertex connectivity satisfies $\kappa(G) = k$ and $\kappa(G - e) < k$ for every edge $e \in E(G)$. A minimally $k$-connected graph of order $n$ is *optimal* if it maximizes $\overline{\kappa}(G)$ among all minimally $k$-connected graphs of order $n$.

For every integer $k \ge 3$ and every $n \ge 2k + 1$, must every optimal minimally $k$-connected graph $G$ of order $n$ be *degree-partitioned*, i.e., bipartite with partite sets $\{v \in V(G) : \deg(v) = k\}$ and $\{v \in V(G) : \deg(v) > k\}$?

> "Based on a recent structure result for minimally 2-connected graphs we conjecture that, for every integer $k \ge 3$, if $G$ is an optimal minimally $k$-connected graph of order $n \ge 2k+1$, then $G$ is bipartite, with the set of vertices of degree $k$ and the set of vertices of degree exceeding $k$ as its partite sets."
> — Lucas Mol, Ortrud R. Oellermann, and Vibhav Oswal, *On the Average (Edge-)Connectivity of Minimally $k$-(Edge-)Connected Graphs* (`arXiv:2106.04083v2`, Abstract; Conjecture 1.2).

The formalization in [TC1168.lean](../../Boundless/Problems/Curated/TC1168.lean) fixes both the duplicate-direct-edge and non-simple-walk bugs in the submitted batch file via simple paths [`IsSimplePath`](../../Boundless/Problems/Curated/TC1168.lean#L45) (`Nodup`) and injective internally disjoint path families [`LocalConnAtLeast`](../../Boundless/Problems/Curated/TC1168.lean#L55), defining [`IsMinimallyKConnected`](../../Boundless/Problems/Curated/TC1168.lean#L93), [`IsOptimalMinimallyKConnected`](../../Boundless/Problems/Curated/TC1168.lean#L108), [`IsBipartiteByDegreeK`](../../Boundless/Problems/Curated/TC1168.lean#L117), and [`OptimalMinimallyKConnectedBipartite`](../../Boundless/Problems/Curated/TC1168.lean#L125), verified by [`sanity_K2_local_conn_eq_one`](../../Boundless/Problems/Curated/TC1168.lean#L134) and [`sanity_K34_bipartite_by_deg3`](../../Boundless/Problems/Curated/TC1168.lean#L184).

## Known

From the source abstract (arXiv:2106.04083):

> "Let $G$ be a graph of order $n$ and let $u,v$ be vertices of $G$."


- For $k = 2$, Casablanca, Mol, and Oellermann (`arXiv:1810.01972v2`, 2021) proved that every optimal minimally $2$-connected graph of order $n \ge 5$ is degree-partitioned bipartite, and deduced the sharp asymptotic bound $\overline{\kappa}(G) < \frac{9}{4}$.
- Mol, Oellermann, and Oswal (`arXiv:2106.04083v2`, *Bull. ICA* 94, 2022) proved that if Conjecture 1.2 holds for $k \ge 3$, then $\overline{\kappa}(G) \le k + \frac{k(n-2)^2}{8n(n-1)} < \frac{9}{8}k$ for every minimally $k$-connected graph $G$ of order $n$, and constructed an infinite family of degree-partitioned minimally $k$-connected graphs achieving $\overline{\kappa}(G) \to \frac{9}{8}k$ asymptotically. They also posed the analogous companion conjecture for optimal minimally $k$-edge-connected graphs.

## Sources

- Lucas Mol, Ortrud R. Oellermann, and Vibhav Oswal, *On the Average (Edge-)Connectivity of Minimally $k$-(Edge-)Connected Graphs*, `arXiv:2106.04083v2` [math.CO], 22 Jul 2021 (*Bulletin of the Institute of Combinatorics and its Applications* 94, 2022, pp. 95–110), https://arxiv.org/abs/2106.04083.
- Rocío M. Casablanca, Lucas Mol, and Ortrud R. Oellermann, *Average connectivity of minimally 2-connected graphs and average edge-connectivity of minimally 2-edge-connected graphs*, `arXiv:1810.01972v2` [math.CO], 23 Oct 2018, https://arxiv.org/abs/1810.01972.
