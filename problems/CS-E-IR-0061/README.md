# Polynomial-Time Optimal Centroid Codebook Selection for Bounded-Error Progressive MaxSim Multi-Vector Pruning

## Question

Resolve the open problem **Polynomial-Time Optimal Centroid Codebook Selection for Bounded-Error Progressive MaxSim Multi-Vector Pruning** in Information Retrieval and Vector Databases — Multi-Vector MaxSim Quantization. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch749D4D6.Domain5.DB2176_OptimalMaxSimQuantizationCodebook` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2176` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Ximu Zeng, Yutong Gou, Boyuan Wu, Alexandr Guzhva, Li Liu, Themis Palpanas, Kai Zheng, Cheng Long (2026-12-01), arXiv:2612.00706v1 [cs.IR; cs.DB], SiftMax: Progressive MaxSim Reranking with Quantization Bounds for Multi-vector Retrieval (https://arxiv.org/abs/2612.00706) in Information Retrieval and Vector Databases — Multi-Vector MaxSim Quantization.

Background from the primary source abstract: Multi-vector retrieval captures fine-grained query-document interactions through MaxSim scoring, but evaluating these interactions remains expensive even after a dense retriever narrows the corpus to a candidate set. We present SiftMax, a progressive MaxSim reranking framework that uses quantization bounds to prune uncompetitive candidates and selectively refine token-level similarities. SiftMax composes RaBitQ inner-product bounds into token-level maximum similarity bounds and document-level MaxSim bounds. It first evaluates inexpensive 1-bit codes to filter candidates, then selectively accesses additional quantization bits for higher-precision scoring. To strengthen pruning, we derive a centroid optimization objective targeting expected squared inner-product error bounds, using the unit-norm property of ColBERT query vectors. We further introduce query bound propagation, which exploits similarities among query vectors to bound unevaluated token interactions and enable earlier document termination. Vector-pair skipping and early termination further reduce higher-precision computation, and final ranking uses quantized score estimates without retaining the original document vectors. On Science, at a MaxSim-ranking recall of 0.90, a pipeline with dense retrieval and SiftMax achieves 9.1x and 10.1x the QPS of PLAID and LEMUR, respectively.

Verbatim excerpt from the primary source abstract: "On Science, at a MaxSim-ranking recall of 0.90, a pipeline with dense retrieval and SiftMax achieves 9.1x and 10.1x the QPS of PLAID and LEMUR, respectively."

## Sources

- [SiftMax: Progressive MaxSim Reranking with Quantization Bounds for Multi-vector Retrieval (arXiv:2612.00706)](https://arxiv.org/abs/2612.00706)
