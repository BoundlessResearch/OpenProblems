# Edge-disjoint realizations of tree degree sequences: do $k$ tree degree sequences with no common leaf always pack?

## Question

Let $n\ge4$, $k\ge2$, and let $d^{(1)},\dots,d^{(k)}$ be tree degree sequences on the vertex set $[n]$ (each $d^{(r)}_v\ge1$ and $\sum_v d^{(r)}_v=2n-2$) such that every vertex has degree $1$ in at most one of the sequences. Do there always exist pairwise edge-disjoint trees $T_1,\dots,T_k$ on $[n]$ with $T_r$ having degree sequence $d^{(r)}$? (Tree version; the formal statement also assumes the necessary condition $\sum_r d^{(r)}_v\le n-1$.)

## Known

Kundu (1974) showed that two tree degree sequences have edge-disjoint tree realizations iff their sum is graphical, and (1975) that three do when every vertex has total degree at least $5$. Gollakota, Hardt and Miklós (arXiv:1704.03148) posed the conjecture above (tree degree sequences without common leaves), proved $k=4$ and gave a computer-aided proof for $k=5$. Miklós, Schlafly, Wang and Wei (arXiv:1905.05986) restate it in their abstract and state the stronger caterpillar conjecture (Conjecture 1 there): the trees can be chosen to be caterpillars (non-leaf vertices forming a path). They prove the caterpillar version, hence the tree version, for $k\le4$ and for $n\ge\max\{22k-11,396\}$. The tree version is open for general $k$. Re-checked against arXiv searches and the OpenAI/Valency lists (December 2026): no resolution found.

In the primary source ([arXiv:1905.05986](https://arxiv.org/abs/1905.05986)), the authors state verbatim: "We conjecture that an arbitrary number of tree degree sequences have edge disjoint realizations if every vertex is a leaf in at most one tree."

## Sources

- [Edge Disjoint Caterpillar Realizations (Miklós, Schlafly, Wang, Wei)](https://arxiv.org/abs/1905.05986)
- [Packing tree degree sequences (Gollakota, Hardt, Miklós)](https://arxiv.org/abs/1704.03148)
- [Packing tree degree sequences (Bérczi, Király, Liu, Miklós)](https://arxiv.org/abs/1704.07112)
