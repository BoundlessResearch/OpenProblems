# Deterministic Three-Pass Semi-Streaming Algorithm for Exact Weighted Global Minimum Cut

## Question

Resolve the open problem **Deterministic Three-Pass Semi-Streaming Algorithm for Exact Weighted Global Minimum Cut** in Streaming Graph Algorithms — Three-Pass Exact Minimum Cut. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch756D4D6.Domain6.TC3282_DetThreePassWeightedMinCutSemiStream` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3282` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Bojun Liu, S. Clif Liu, Shuaibo Yang (2026-12-30), arXiv:2612.49093v1 [cs.DS], Exact Weighted Minimum Cut in Three Passes (https://arxiv.org/abs/2612.49093) in Streaming Graph Algorithms — Three-Pass Exact Minimum Cut.

Background from the primary source abstract: We present a randomized three-pass semi-streaming algorithm for the exact global minimum cut problem in general weighted undirected graphs. The input is an arbitrary-order dynamic stream of signed integer edge updates, with nonnegative final edge weights. With high probability, our algorithm uses \widetilde{O}(n) bits, runs in total time \widetilde{O}(M+n), has polylogarithmic worst-case update time, and outputs the minimum cut value together with a compact cactus representation of all minimum cuts. The algorithm first constructs a constant-factor cut sparsifier and an O(\log n)-tree cover. In the second pass, it computes all fundamental-cut 

Verbatim excerpt from the primary source abstract: "Thus, three passes are necessary and sufficient for exact weighted global minimum cut in semi-streaming space."

## Sources

- [Exact Weighted Minimum Cut in Three Passes (arXiv:2612.49093)](https://arxiv.org/abs/2612.49093)
