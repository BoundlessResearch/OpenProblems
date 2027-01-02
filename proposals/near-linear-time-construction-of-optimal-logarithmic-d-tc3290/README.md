# Near-Linear-Time Construction of Optimal Logarithmic-Depth Shortest Path Decompositions for K_h-Minor-Free Graphs

## Question

Resolve the open problem **Near-Linear-Time Construction of Optimal Logarithmic-Depth Shortest Path Decompositions for K_h-Minor-Free Graphs** in Graph Algorithms — Minor-Free Shortest Path Decompositions. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch758D4D6.Domain6.TC3290_MinorFreeOptimalLogDepthSPDNearLinearTime` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3290` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Michal Wlodarczyk (2026-12-22), arXiv:2612.36862v1 [cs.DS], Polylogarithmic Shortest Path Decompositions for Minor-free Graphs in Near-linear Time (https://arxiv.org/abs/2612.36862) in Graph Algorithms — Minor-Free Shortest Path Decompositions.

Background from the primary source abstract: Abraham and Gavoille (PODC '06) proved that an $n$-vertex graph that excludes the clique $K_h$ as a minor can be decomposed by recursively removing a shortest path from each connected component so that the recursion depth is $O_h(\log n)$. They also showed how to algorithmically construct such a ``shortest path decomposition'' by processing a structural decomposition of a minor-free graph in polynomial time. Chang and Conroy (FOCS '25) asked for a more efficient construction, which so far has been only known on graphs of bounded genus. In this work we show that, for an $n$-vertex $K_h$-minor-free graph, its shortest path decomposition of depth $h^{O(1)}\cdot\log^7 n$ can be constructed in time $2^{h^{O(1)}}\cdot n\log^{O(1)} n.$ While the correctness proof relies on the Graph Minor Structure Theorem, our algorithm does not need access to the structural decomposition. Our construction works not only with shortest paths but with ancestor-descendant paths from any family of spanning trees. Our decomposition algorithm allows us to lift several results from planar graphs and digraphs to every class with excluded minor $K_h$. These include: 1. $(1+\epsilon)$-approximate distance oracle with near-linear preprocessing time and polylogarithmic query time, 2. directed reachability oracle with near-linear preprocessing time and polylogarithmic query time, 3. dynamic data structure for maintaining directed reachability with query/update time $\widetilde{O}_h(n^{2/3})$.

Verbatim excerpt from the primary source abstract: "dynamic data structure for maintaining directed reachability with query/update time $\widetilde{O}_h(n^{2/3})$."

## Sources

- [Polylogarithmic Shortest Path Decompositions for Minor-free Graphs in Near-linear Time (arXiv:2612.36862)](https://arxiv.org/abs/2612.36862)
