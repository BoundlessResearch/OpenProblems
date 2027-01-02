# Dynamic Two-Tier Exact k-Nearest-Neighbor Vector Indexing with Worst-Case Sublinear Screening Survivors

## Question

Resolve the open problem **Dynamic Two-Tier Exact k-Nearest-Neighbor Vector Indexing with Worst-Case Sublinear Screening Survivors** in Database Indexing and Exact High-Dimensional Vector Search. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch747D4D6.Domain5.DB2172_ExactSublinearSurvivorVectorIndex` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2172` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Dongfang Zhao (2026-11-22), arXiv:2611.29252v1 [cs.DC; cs.DB; cs.IR], Zarc: Exact Nearest Neighbors over a Billion Vectors in Seconds (https://arxiv.org/abs/2611.29252) in Database Indexing and Exact High-Dimensional Vector Search.

Background from the primary source abstract: Exact k-nearest-neighbor vector search lies on the critical path of machine learning systems, from sparse attention in the latest large language models (LLMs) to long-context memories and training-data deduplication. Exhaustive GPU search scans the whole dataset for every query, while approximate indexes return inexact neighbors. Recent methods skip almost every vector with a cheap half-precision proof that it lies too far away, but only on one GPU that holds the whole dataset. Our insight is to keep only the short rows of these proofs in GPU memory and to fetch the few remaining full vectors from host memory. Our system, Zarc, answers Euclidean, cosine, inner-product, and filtered queries exactly under updates. On four H100 GPUs, it answers 10,000 exact queries over one billion vectors in 1.1 seconds instead of five minutes. On eleven open LLMs, it retrieves the exact top-10 attention keys 2.2x to 13.1x faster than exhaustive search. In sparse attention over one million tokens, it runs 3.1x faster than bf16 selection with FlashInfer, which misses the exact top-64 for most queries.

Verbatim excerpt from the primary source abstract: "In sparse attention over one million tokens, it runs 3.1x faster than bf16 selection with FlashInfer, which misses the exact top-64 for most queries."

## Sources

- [Zarc: Exact Nearest Neighbors over a Billion Vectors in Seconds (arXiv:2611.29252)](https://arxiv.org/abs/2611.29252)
