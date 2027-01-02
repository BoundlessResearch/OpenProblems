# Polynomial-Time Optimal Portal Centroid Graph Construction Under Fixed Probing Budget for Range-Filtered Hierarchical IVF Search

## Question

Resolve the open problem **Polynomial-Time Optimal Portal Centroid Graph Construction Under Fixed Probing Budget for Range-Filtered Hierarchical IVF Search** in Vector Databases and Hybrid Indexing — Range-Filtered ANN Search. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch750D4D6.Domain5.DB2178_OptimalPortalCentroidRoutingBudget` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2178` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Sangqi Zhang, Liwei Wang, Shuhao Zhang, Yujie Shu, Qing Xie, Zhiyong Peng (2026-12-22), arXiv:2612.37231v1 [cs.DB], HIG: A Balanced Hierarchical IVF Index for Efficient Range-Filtered Vector Search (https://arxiv.org/abs/2612.37231) in Vector Databases and Hybrid Indexing — Range-Filtered ANN Search.

Background from the primary source abstract: Filtered vector search has become a fundamental capability in modern retrieval systems, as many applications need to combine semantic nearest-neighbor search with structured constraints. Applications such as online product search and RAG systems require vector indexes to serve metadata-filtered queries while incorporating incremental data. Existing hybrid indexes, however, cannot balance query performance and update throughput on such evolving workloads. To address this challenge, we propose HIG, a dynamically updatable index that augments a two-level IVF hierarchy with portal centroid graph refinement, enabling cross-partition routing repair

Verbatim excerpt from the primary source abstract: "Experiments show that HIG achieves the highest trade-off across all three evaluated datasets, demonstrating the best overall balance between query and update performance."

## Sources

- [HIG: A Balanced Hierarchical IVF Index for Efficient Range-Filtered Vector Search (arXiv:2612.37231)](https://arxiv.org/abs/2612.37231)
