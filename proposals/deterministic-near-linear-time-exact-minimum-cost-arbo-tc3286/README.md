# Deterministic Near-Linear-Time Exact Minimum-Cost Arborescence Packing in Directed Graphs

## Question

Resolve the open problem **Deterministic Near-Linear-Time Exact Minimum-Cost Arborescence Packing in Directed Graphs** in Combinatorial Optimization — Min-Cost Arborescence Packing. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch757D4D6.Domain6.TC3286_DetNearLinearMinCostArbPacking` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3286` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Henry Fleischmann, Thatchaphol Saranurak, Benyu Wang, Zhaienhe Zhou (2026-12-16), arXiv:2612.22926v2 [cs.DS], Exact (Min-Cost) Arborescence Packing and Tree Packing in Almost-Linear Time (https://arxiv.org/abs/2612.22926) in Combinatorial Optimization — Min-Cost Arborescence Packing.

Background from the primary source abstract: We give a randomized algorithm for min-cost exact arborescence packing in $m^{1+o(1)}$ time when the cost is bounded by a polynomially large $W$, which improves previous works [Gab95, BHKP08, Zho26] even when costs are not involved. In undirected graphs, we also give min-cost $k$-tree packing when the graph contains $k$ edge-disjoint spanning trees in $m^{1+o(1)}$ time independent of $k$. The results also extend to the min-cost version of $k$-intersection [Gab95] and forest packing for general graphs, by a simple reduction. Our algorithm extends the novel iterative arborescence sampling procedure discovered in [FLSW26]. We show that, by performing the mixing flow subroutine using min-cost flows, after $O(\log n)$ rounds of sampling, one can not only recover the directed minimum cut, but also recover the union of all arborescences in the min-cost arborescence packing by looking at the underlying flow. We then use a similar iterative tree sampling procedure to split the underlying undirected graph into spanning trees, and finally use a new and simple combinatorial approach by tree exchange to recover the arborescence packing given the spanning tree packing.

Verbatim excerpt from the primary source abstract: "We then use a similar iterative tree sampling procedure to split the underlying undirected graph into spanning trees, and finally use a new and simple combinatorial approach by tree exchange to recover the arborescence packing given the spanning tree packing."

## Sources

- [Exact (Min-Cost) Arborescence Packing and Tree Packing in Almost-Linear Time (arXiv:2612.22926)](https://arxiv.org/abs/2612.22926)
