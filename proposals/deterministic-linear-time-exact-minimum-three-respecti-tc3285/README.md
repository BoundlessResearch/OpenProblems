# Deterministic Linear-Time Exact Minimum Three-Respecting Cut in Weighted Undirected Graphs

## Question

Resolve the open problem **Deterministic Linear-Time Exact Minimum Three-Respecting Cut in Weighted Undirected Graphs** in Graph Algorithms — Near-Minimum Cuts and Tree-Respecting Cuts. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch757D4D6.Domain6.TC3285_DetLinearTimeMin3RespectingCut` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3285` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Mu-Xia Sun (2026-12-24), arXiv:2612.41440v1 [cs.DS], Near-Minimum Cuts and Minimum Cuts in Weighted Graphs: Structure and Deterministic Linear-Time Algorithms (https://arxiv.org/abs/2612.41440) in Graph Algorithms — Near-Minimum Cuts and Tree-Respecting Cuts.

Background from the primary source abstract: By the classical cactus theorem, the vertices of a weighted undirected graph can be arranged on a circle so that each side of every minimum cut forms an arc. A single circular order may no longer suffice even for cuts arbitrarily close to the minimum. We show that four circular orders suffice for near-minimum cuts. We can choose them so that entire families of related cuts share a common order, allowing us to recover cuts lost under contraction. Our approach yields deterministic linear-time algorithms for three classical cut problems. (i) Global minimum cuts. We find a global minimum cut and construct a labeled cactus representing all minimum cuts in linear time. (ii) Minimum 2-respecting cuts. When cuts are required to cross at most two edges of a given tree, a single cactus may no longer suffice. In linear time, we find a minimum cut under this constraint and represent all optimal cuts by a constant number of labeled cacti. In both (i) and (ii), our linear-time algorithms also count the distinct cuts in the represented family and build an index. Given any two vertices, the index reports in constant time how many of these cuts separate them. (iii) Vertex partitions. We compute in linear time both the partition induced by all near-minimum cuts and the Kawarabayashi--Thorup partition induced by the nontrivial ones. This improves on a randomized near-linear-time algorithm for a narrower range of cut weights. For either partition, we can identify a separating cut in constant time for any two vertices in different classes. The linear-time bounds for all three problems hold in two models of computation. For real edge weights, we assume that addition, subtraction and comparison take constant time. For binary integers and aligned fixed-point weights of arbitrary length, both time and space are linear in the number of input words. This running time is optimal even on paths.

Verbatim excerpt from the primary source abstract: "This running time is optimal even on paths."

## Sources

- [Near-Minimum Cuts and Minimum Cuts in Weighted Graphs: Structure and Deterministic Linear-Time Algorithms (arXiv:2612.41440)](https://arxiv.org/abs/2612.41440)
