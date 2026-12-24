# Is it NP-hard to decide whether a graph has outerthickness at most 2?

## Question

The outerthickness of a graph is the minimum number of outerplanar subgraphs whose union is the graph. Is it NP-hard to decide, given a finite, undirected, simple graph $G$, whether $G$ has outerthickness at most 2 (that is, whether its edges can be partitioned into two outerplanar graphs)?

## Known

Bibrowski and Masařík (Edge-decomposition into Two Triangular Forests is NP-complete, arXiv:2607.13999, July 2026) write in their conclusions: "In particular, the complexity of deciding whether a graph has outerthickness at most 2 remains open for general graphs." For planar graphs, every planar graph has outerthickness at most 2, constructible in $O(n)$ time (Gonçalves, STOC 2005). They add that NP-hardness would, through a parameter-preserving reduction (Balko, Hliněný, Masařík, Orthaber, Vogtenhuber and Wagner, GD 2024, LIPIcs.GD.2024.18, Theorem 6), also give NP-hardness of deciding uncrossed number at most 2. Lee, Liu and Tsai (ICALP 2026, LIPIcs Vol. 374, 137:1–137:14; arXiv:2602.07607) proved NP-hardness of edge-partitioning into $k\ge3$ parts for any proper graph class closed under topological minors and 1-sums and containing a triangle ($C_3$), covering outerthickness at most $k$ for $k\ge3$; partitioning into two forests (arboricity 2) is polynomial, and Bibrowski and Masařík show that partitioning into two triangular forests is NP-complete even for graphs of maximum degree at most 9. The problem is in NP. Re-checked in December 2026: arXiv and web searches found no resolution or claim.

## Sources

- [Edge-decomposition into Two Triangular Forests is NP-complete](https://arxiv.org/abs/2607.13999)
- [Determining the Outerthickness of Graphs Is NP-Hard (ICALP 2026, LIPIcs 374)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.137)
