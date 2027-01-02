# Exact O(n^{1/3})-Bit Planar Distance Labeling Scheme Removing Polylogarithmic Overhead

## Question

Resolve the open problem **Exact O(n^{1/3})-Bit Planar Distance Labeling Scheme Removing Polylogarithmic Overhead** in Graph Algorithms and Compact Routing — Planar Distance Labels. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch753D4D6.Domain6.TC3269_ExactCubeRootPlanarDistanceLabels` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3269` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Noy Rotbart, David Adjiashvili (2026-12-25), arXiv:2612.42316v1 [cs.DS], Planar Distance and Routing Labels with O~(n^{1/3}) Bits (https://arxiv.org/abs/2612.42316) in Graph Algorithms and Compact Routing — Planar Distance Labels.

Background from the primary source abstract: More than two decades ago, Gavoille, Peleg, Pérennes and Raz proved that exact distance labels for $n$-vertex unweighted planar graphs need $\Omega(n^{1/3})$ bits, and asked for the right exponent. Independently of Alstrup and Jensen, we show that labels of $O(n^{1/3}\log^{8}n)$ bits suffice. We also give exact shortest-path routing labels of $\tilde{O}(n^{1/3})$ bits, optimal up to polylogarithmic factors by a lower bound of Abraham, Gavoille and Malkhi. To our knowledge these are the first routing labels below $\sqrt n$. The core of both results is a labeling scheme for the minimum of two distance profiles along a shortest path of length $k$, using $\tilde{O}(\sqrt k)$ bits. All constructions are deterministic and take polynomial time.

Verbatim excerpt from the primary source abstract: "All constructions are deterministic and take polynomial time."

## Sources

- [Planar Distance and Routing Labels with $\tilde{O}(n^{1/3})$ Bits (arXiv:2612.42316)](https://arxiv.org/abs/2612.42316)
