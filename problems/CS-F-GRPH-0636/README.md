# Does Every 3-Connected Planar Graph Have a Spanning 3-Tree Whose Dual Co-Tree Is Also a 3-Tree? (Grünbaum's 1970 Conjecture)

## Question

Let $G = (V, E)$ be a simple, undirected, planar, 3-vertex-connected graph, and let $G^* = (V^*, E^*)$ be its uniquely determined planar dual. For any spanning tree $T$ of $G$, cut–cycle duality guarantees that the complementary dual edge set $\neg T^* := (V^*, (E(G) \setminus E(T))^*)$ is a spanning tree of $G^*$ (the *co-tree* of $T$). A *$k$-tree* is a spanning tree of maximum degree at most $k$.

Does every simple 3-connected planar graph $G$ admit a spanning tree $T$ such that both $T$ and its dual co-tree $\neg T^*$ have maximum degree at most $3$?

> "Grünbaum conjectured in 1970 that every planar 3-connected graph $G$ contains a spanning tree $T$ such that both $T$ and its co-tree have maximum degree at most 3. While Grünbaum's conjecture remains open, Biedl proved that there is a spanning tree $T$ such that $T$ and its co-tree have maximum degree at most 5. By using new structural insights into Schnyder woods, we prove that there is a spanning tree $T$ such that $T$ and its co-tree have maximum degree at most 4."
> — Christian Ortlieb and Jens M. Schmidt, *Toward Grünbaum's Conjecture* (`arXiv:2402.05681v1` / SWAT 2024, Abstract and Section 1, citing Branko Grünbaum 1970, p. 1148).

The formalization in [FM587.lean](../../Boundless/Problems/Curated/FM587.lean) couples a planar graph and its planar dual rigidly via a genus-$0$ combinatorial map [`PlanarMap`](../../Boundless/Problems/Curated/FM587.lean#L32), formalizes simplicity [`IsSimple`](../../Boundless/Problems/Curated/FM587.lean#L73), 3-vertex-connectivity [`Is3Connected`](../../Boundless/Problems/Curated/FM587.lean#L84), primal and dual spanning trees [`IsPrimalSpanningTree`](../../Boundless/Problems/Curated/FM587.lean#L101) / [`IsDualSpanningTree`](../../Boundless/Problems/Curated/FM587.lean#L106), dart-counted degrees [`primalDeg`](../../Boundless/Problems/Curated/FM587.lean#L111) / [`dualDeg`](../../Boundless/Problems/Curated/FM587.lean#L115), the conjecture [`GrunbaumDual3TreeConjecture`](../../Boundless/Problems/Curated/FM587.lean#L121), and the Euler co-tree cardinality identity [`sanity_cotree_card`](../../Boundless/Problems/Curated/FM587.lean#L134).

## Known

- Barnette (1966) proved that every planar 3-connected graph has a spanning 3-tree, without constraining the maximum degree of the dual co-tree.
- Grünbaum (1970) conjectured the simultaneous primal–dual strengthening that both $T$ and $\neg T^*$ can be chosen with maximum degree at most $3$.
- Biedl (2014) proved the existence of a spanning 5-tree whose co-tree is also a 5-tree.
- Ortlieb and Schmidt (`arXiv:2402.05681v1`, SWAT 2024) improved the simultaneous bound to maximum degree at most $4$ for both $T$ and $\neg T^*$ (via an $O(n^2)$-time algorithm using minimal Schnyder woods and compatible ordered path partitions), leaving the conjectured bound of $3$ open.

From the abstract of arXiv:2402.05681: "Grünbaum conjectured in 1970 that every planar 3-connected graph $G$ contains a spanning tree $T$ such that both $T$ and its co-tree have maximum degree at most 3."

## Sources

- Christian Ortlieb and Jens M. Schmidt, *Toward Grünbaum's Conjecture*, `arXiv:2402.05681v1` [cs.DM], Feb 2024 (SWAT 2024), https://arxiv.org/abs/2402.05681.
