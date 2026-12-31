# Does Every 2k-Edge-Connected Planar Graph Admit a Circular (2 + 2/k)-Flow (k >= 3)?

## Question

For integers $a \ge 2b > 0$, a *circular $a/b$-flow* on a finite loopless multigraph $G = (V, E)$ (with an arbitrary reference orientation) is an integer flow $f : E \to \mathbb{Z}$ satisfying flow conservation at every vertex and $b \le |f(e)| \le a - b$ on every edge $e \in E$. Existence of a circular $a/b$-flow is independent of the chosen reference orientation and depends only on the ratio $a/b$.

Does every finite loopless $2k$-edge-connected planar multigraph ($k \ge 3$) admit a circular $(2 + 2/k)$-flow, i.e., a nowhere-zero integer flow taking values in $\{\pm k, \pm(k+1), \pm(k+2)\}$?

> "The Planar Circular Flow Conjecture states that every $2k$-edge-connected planar graph admits a circular $(2 + 2/k)$-flow. The cases $k = 1$ and $k = 2$ are equivalent to the Four Color Theorem and Grötzsch's 3-Color Theorem. For $k \ge 3$, the conjecture remains open."
> — Daniel W. Cranston and Jiaao Li, *Circular Flows in Planar Graphs* (`arXiv:1812.09833v1` / *SIAM J. Discrete Math.* 34(1), 2020, Abstract and Conjecture 1.1).

The formalization in [FM586.lean](../../Boundless/Problems/Curated/FM586.lean) represents connected finite loopless planar multigraphs combinatorially via genus-$0$ Edmonds–Heffter–Ringel rotation systems [`PlanarMap`](../../Boundless/Problems/Curated/FM586.lean#L37), defines $m$-edge-connectivity [`IsEdgeConnected`](../../Boundless/Problems/Curated/FM586.lean#L87) and circular $a/b$-flows [`IsCircularFlow`](../../Boundless/Problems/Curated/FM586.lean#L96), states [`PlanarCircularFlowConjecture`](../../Boundless/Problems/Curated/FM586.lean#L105), and verifies non-vacuity on the $2$-edge-connected dipole [`dipole2`](../../Boundless/Problems/Curated/FM586.lean#L113) via [`sanity_dipole2_flow`](../../Boundless/Problems/Curated/FM586.lean#L167).

## Known

From the source abstract (arXiv:1812.09833):

> "For integers $a\ge 2b>0$, a \emph{circular $a/b$-flow} is a flow that takes values from $\{\pm b, \pm(b+1), \dots, \pm(a-b)\}$."


- By planar flow–coloring duality, $k = 1$ (circular $4$-flow) is equivalent to the Four Color Theorem, and $k = 2$ (circular $3$-flow) is equivalent to Grötzsch's 3-Color Theorem for triangle-free planar graphs.
- Multiple edges are essential for $k \ge 3$, since every simple planar graph has minimum degree at most $5$ and thus cannot be $6$-edge-connected.
- Planarity is also essential: Jaeger's stronger non-planar Circular Flow Conjecture ($4k$-edge-connected graphs admit circular $(2 + 1/k)$-flows) was disproved for all $k \ge 3$ by Han, Li, Wu, and Zhang (2018).
- For planar graphs, Lovász, Thomassen, Wu, and Zhang (2013) proved that every $(6k-2)$-edge-connected graph admits a circular $(2 + 1/k)$-flow; Dvořák and Postle (2017) proved that every $(4k+4)$-edge-connected planar graph admits a circular $(2 + 2/k)$-flow; Cranston and Li (`arXiv:1812.09833`, SIDMA 2020) improved this to $(4k-2)$-edge-connected planar graphs for $k \ge 3$ (and $8$-edge-connected for $k = 3$); the full $2k$-edge-connected threshold remains open for every $k \ge 3$ (reconfirmed in `arXiv:2603.24292`, 2026).

## Sources

- Daniel W. Cranston and Jiaao Li, *Circular Flows in Planar Graphs*, `arXiv:1812.09833v1` [math.CO], Dec 2018 (*SIAM J. Discrete Math.* 34(1), 2020, pp. 497–519), https://arxiv.org/abs/1812.09833.
- Daniel W. Cranston and Jiaao Li, *Orientations of 10-Edge-Connected Planar Multigraphs and Applications*, `arXiv:2603.24292`, Mar 2026 (*J. Graph Theory*, 2026), https://arxiv.org/abs/2603.24292.
