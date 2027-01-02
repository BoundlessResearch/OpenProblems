# Polynomial-Time Optimal Static Seed-Set Selection Maximizing Worst-Case Ephemeral Recall under Posting-List Size Budgets

## Question

Resolve the open problem **Polynomial-Time Optimal Static Seed-Set Selection Maximizing Worst-Case Ephemeral Recall under Posting-List Size Budgets** in Information Retrieval and Streaming Indexing — Approximate Reverse Indexing. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch758D4D6.Domain5.DB2194_ApproxReverseIndexOptimalSeedSelectionPolyTime` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2194` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Joseph Zhu, Nicholas Yang, Hongxi Jin, Haoteng Yin, Hui Miao (2026-11-30), arXiv:2612.00284v1 [cs.IR], Approximate Reverse Indexing for Ephemeral Content Retrieval (https://arxiv.org/abs/2612.00284) in Information Retrieval and Streaming Indexing — Approximate Reverse Indexing.

Background from the primary source abstract: Live streams are available only while a creator is broadcasting, creating a distinct content-retrieval problem for recommendations. Retrieving relevant live streams at scale requires freshness, coverage across long-tail watch histories, and low compute cost. Existing approximate nearest-neighbor (ANN) architectures cannot satisfy all three requirements at once: batch indexes go stale, while streaming scans demand high serving compute. We present Approximate Reverse Indexing (ARI), which exploits the asymmetry between serving query rates and candidate publish rates. At publish time, ARI matches active streams against a shared static seed index and writes them to key-value posting lists, keeping serving compute low while maintaining freshness. To satisfy coverage, ARI adds a 1-NN lookup over the same seed index at query time. We deployed ARI in YouTube Live's recommendation system, where it more than doubled item hit rate and increased live-stream views by 1.30% and daily engaged users by 1.16% over an exact reverse-indexing baseline using five times fewer seeds, while keeping serving compute independent of active corpus size.

Verbatim excerpt from the primary source abstract: "We deployed ARI in YouTube Live's recommendation system, where it more than doubled item hit rate and increased live-stream views by 1.30% and daily engaged users by 1.16% over an exact reverse-indexing baseline using five times fewer seeds, while keeping serving compute independent of active corpus size."

## Sources

- [Approximate Reverse Indexing for Ephemeral Content Retrieval (arXiv:2612.00284)](https://arxiv.org/abs/2612.00284)
