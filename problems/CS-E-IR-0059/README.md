# Polynomial-Time Minimum-Page-IO Adjacency-List Co-Location Packing for Large-k Graph ANNS on Solid-State Storage

## Question

Resolve the open problem **Polynomial-Time Minimum-Page-IO Adjacency-List Co-Location Packing for Large-k Graph ANNS on Solid-State Storage** in Storage Engines and Vector Databases — Disk-Hybrid Large-k ANNS. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch752D4D6.Domain5.DB2182_MinPageIORevANNAdjacencyPacking` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2182` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Qiao Liang, Zhiguang Chen, Yue Yu, Nong Xiao (2026-12-14), arXiv:2612.21696v1 [cs.DB; cs.IR], Return of the Graph: Cost-Effective Large-k ANNS for Production Search and Recommendation (https://arxiv.org/abs/2612.21696) in Storage Engines and Vector Databases — Disk-Hybrid Large-k ANNS.

Background from the primary source abstract: Production search and recommendation return hundreds to thousands of results for downstream reranking. Existing disk-based ANNS systems then spend most I/Os fetching on-disk full-precision vectors of candidates already discovered, which lowers throughput and raises latency. Under typical search and recommendation settings, adjacency lists take most of a graph index's space. RevANN keeps vectors in DRAM and packs the adjacency lists of nearby vectors into shared SSD pages. At 90% recall it serves 4.8 to 10x the QPS per dollar of Helmsman and PipeANN, and matches in-memory HNSW's (0.7 to 1.1x) with 4 to 10x less DRAM.

Verbatim excerpt from the primary source abstract: "At 90% recall it serves 4.8 to 10x the QPS per dollar of Helmsman and PipeANN, and matches in-memory HNSW's (0.7 to 1.1x) with 4 to 10x less DRAM."

## Sources

- [Return of the Graph: Cost-Effective Large-k ANNS for Production Search and Recommendation (arXiv:2612.21696)](https://arxiv.org/abs/2612.21696)
