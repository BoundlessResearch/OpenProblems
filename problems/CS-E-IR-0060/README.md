# Polynomial-Time Minimum-Space Composable Base Graph Family Construction for Arbitrary Boolean Attribute Predicates

## Question

Resolve the open problem **Polynomial-Time Minimum-Space Composable Base Graph Family Construction for Arbitrary Boolean Attribute Predicates** in Vector Databases and Hybrid Search — Composable Graph Indexes. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch751D4D6.Domain5.DB2180_MinSpaceComposableHybridGraphIndex` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2180` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Tengyue Guo, Bin Wang, Ziwen Song, Xiaochun Yang (2026-12-16), arXiv:2612.25910v1 [cs.DB], A Composable Graph Index for Hybrid Vector Search (https://arxiv.org/abs/2612.25910) in Vector Databases and Hybrid Search — Composable Graph Indexes.

Background from the primary source abstract: Hybrid search combines approximate nearest neighbor search with predicates over structured attributes, such as category or price conditions. For graph-based methods, a graph built over the full dataset typically reflects vector proximity and may lack useful edges among objects satisfying a predicate. When only a small fraction of objects satisfy it, restricting traversal to them may break search paths, while traversing other objects adds overhead. Building separate graphs for the potentially exponential number of subsets would require prohibitive space. The challenge is to provide effective navigation for different predicates while controllin

Verbatim excerpt from the primary source abstract: "At Recall@10 >= 0.90, iPreGraph outperforms all evaluated baselines on most workloads, delivering up to 41.7 times the throughput of the fastest baseline on the same workload."

## Sources

- [A Composable Graph Index for Hybrid Vector Search (arXiv:2612.25910)](https://arxiv.org/abs/2612.25910)
