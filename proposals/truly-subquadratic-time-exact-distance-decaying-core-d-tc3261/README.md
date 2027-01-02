# Truly Subquadratic-Time Exact Distance-Decaying Core Decomposition on Sparse Unweighted Graphs

## Question

Resolve the open problem **Truly Subquadratic-Time Exact Distance-Decaying Core Decomposition on Sparse Unweighted Graphs** in Graph Mining and Cohesive Subgraphs — Distance-Decaying Core Decomposition. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch751D4D6.Domain6.TC3261_SubquadraticDistanceDecayingCoreDecomp` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3261` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Fanchen Bu, Atsushi Miyauchi, Yeongho Kim, Jaewan Chun, Kijung Shin, Francesco Bonchi (2026-12-15), arXiv:2612.23693v1 [cs.DS; cs.SI] (KDD 2027), Distance-Decaying Core Decomposition (https://arxiv.org/abs/2612.23693) in Graph Mining and Cohesive Subgraphs — Distance-Decaying Core Decomposition.

Background from the primary source abstract: Classical $k$-cores are computationally efficient but capture only immediate connections (i.e., neighbors). Distance-generalized cores (Bonchi et al., SIGMOD 2019) incorporate multi-hop neighbors but weight all hops equally, contrary to evidence and intuition that influence weakens with distance. We propose distance-decaying cores, a cohesive subgraph model that captures diminishing influence with distance and generalizes both $k$-cores and distance-generalized cores. We consider the corresponding core decomposition. To avoid repeatedly computing all-pairs shortest paths, we propose BiFiPeel, an exact algorithm that limits recomputation to sm

Verbatim excerpt from the primary source abstract: "Experiments show that distance-decaying cores show more realistic behavior compared to existing models, overall outperforming existing models in downstream applications such as influential node identification, dense subgraph discovery, and shortest path estimation, and BiFiPeel achieves significant speedups (on average $46.2\times$ and up to $261.8\times$) c"

## Sources

- [Distance-Decaying Core Decomposition (arXiv:2612.23693)](https://arxiv.org/abs/2612.23693)
