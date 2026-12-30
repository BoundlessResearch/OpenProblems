# Is 1 - 1/k the smallest fraction of synchronizing road colourings of a primitive k-out-regular digraph (apart from one exceptional 6-vertex digraph)?

## Question

A k-out-regular digraph (directed multigraph with loops, every vertex of out-degree k) is primitive if it is strongly connected and aperiodic. A road colouring labels the k arcs leaving each vertex bijectively with k letters, giving $(k!)^n$ colourings of a digraph on $n$ vertices; it is synchronizing if some word of letters sends every vertex to one common vertex. By the road colouring theorem (Trahtman) every primitive digraph has at least one synchronizing colouring. Conjecture (Gusev and Szykuła): for $k\ge 2$, every primitive k-out-regular digraph, other than the single exceptional 6-vertex digraph $\mathcal G_{30}$ (k = 2, with only 30 of 64 colourings synchronizing), has at least a $(k-1)/k$ fraction of synchronizing colourings. Is this true?

## Known

Gusev and Szykuła (CIAA 2015, arXiv:1508.02133) state in the abstract: "we conjecture that 1 − 1/k is the smallest possible fraction of synchronizing colorings, except for a single exceptional example on 6 vertices for k = 2." This is their Conjecture 1, verified by exhaustive enumeration for small n and k. The bound is attained: for every n > 3 there is a k-out-regular digraph with n vertices whose synchronizing ratio is exactly (k-1)/k, and for every d ≥ 1 and n ≥ 3d there are digraphs with ratio 1 − 1/k^d. The exceptional digraph $\mathcal G_{30}$ (Figure 2 of the paper) has ratio 30/64 and appears to be unique. The conjecture would imply that a uniformly random colouring of a primitive digraph is synchronizing with probability at least 1/2. Gusev and Pribavkina (MFCS 2016) give partial results. A July 2026 arXiv paper (2607.17335, "On totally synchronizing graphs", D'Angeli and Rodaro) still treats it as a conjecture; checked December 2026 by arXiv title and abstract queries and a web search, with no proof found. Relation to the site: this is a counting question on road colourings, not the Černý bound; see CS-D-LANG-0002 (reset word length, parent of the Černý family), which concerns reset word length rather than the proportion of synchronizing colourings.

## Sources

- [On the Number of Synchronizing Colorings of Digraphs (Gusev, Szykuła, CIAA 2015)](https://arxiv.org/abs/1508.02133)
- [On totally synchronizing graphs (D'Angeli, Rodaro, 2026)](https://arxiv.org/abs/2607.17335)
