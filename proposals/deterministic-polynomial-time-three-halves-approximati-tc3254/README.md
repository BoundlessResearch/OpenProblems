# Deterministic Polynomial-Time Three-Halves Approximation for the Metric k-Minimum Spanning Tree Problem

## Question

Resolve the open problem **Deterministic Polynomial-Time Three-Halves Approximation for the Metric k-Minimum Spanning Tree Problem** in Approximation Algorithms and Combinatorial Optimization — k-MST. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch749D4D6.Domain6.TC3254_MetricKMSTThreeHalvesApprox` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3254` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Iman Gholami, MohammadTaghi Hajiaghayi, Peyman Jabbarzade, Mohammad Mahdavi, Changki Yun (2026-12-14), arXiv:2612.22839v1 [cs.DS], A 1.94281-Approximation for k-MST (https://arxiv.org/abs/2612.22839) in Approximation Algorithms and Combinatorial Optimization — k-MST.

Background from the primary source abstract: The $k$-minimum spanning tree problem ($k$-MST) asks for a minimum-cost tree on exactly $k$ vertices of an edge-weighted graph. We give a deterministic polynomial-time $1.94281$-approximation for connected undirected graphs with nonnegative rational edge costs. The algorithm uses past component growth to pay for new connections. It then varies a common vertex budget and reuses a single purchased tree to preserve part of the saving while adjusting the output to exactly $k$ vertices.

Verbatim excerpt from the primary source abstract: "It then varies a common vertex budget and reuses a single purchased tree to preserve part of the saving while adjusting the output to exactly $k$ vertices."

## Sources

- [A 1.94281-Approximation for $k$-MST (arXiv:2612.22839)](https://arxiv.org/abs/2612.22839)
