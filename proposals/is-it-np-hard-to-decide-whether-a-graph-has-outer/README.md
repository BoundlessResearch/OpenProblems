# Is it NP-hard to decide whether a graph has outerthickness at most 2?

## Question

The outerthickness of a graph is the minimum number of outerplanar subgraphs whose union is the graph. Is it NP-hard to decide, given a graph $G$, whether $G$ has outerthickness at most 2 (that is, whether its edges can be partitioned into two outerplanar graphs)?

## Known

Bibrowski and Masařík (Edge-decomposition into Two Triangular Forests is NP-complete, arXiv:2607.13999, July 2026) write in their conclusions: "In particular, the complexity of deciding whether a graph has outerthickness at most 2 remains open for general graphs." They add that NP-hardness would, through a parameter-preserving reduction, also give NP-hardness of deciding uncrossed number at most 2. Lee, Liu and Tsai (ICALP 2026, arXiv:2602.07607) proved NP-hardness of partitioning into $k\ge3$ parts from suitable graph classes, which covers outerthickness at most $k$ for $k\ge3$; partitioning into two forests (arboricity 2) is polynomial, and Bibrowski and Masařík show that partitioning into two triangular forests is NP-complete. The problem is in NP. Re-checked in December 2026: arXiv searches with several phrasings (including title searches), a web search, and the OpenAI and Valency bulk-claim lists found no resolution or claim.

## Sources

- [Edge-decomposition into Two Triangular Forests is NP-complete](https://arxiv.org/abs/2607.13999)
