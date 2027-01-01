# Dynamic and Deterministic Near-Linear-Work Optimal L1-Oblivious Routing on Weighted Graphs

## Question

Let $G = (V, E, w)$ be an undirected $n$-vertex, $m$-edge graph with positive edge weights $w : E \to \mathbb{R}_{>0}$ and polynomial aspect ratio. Kyng, Probst Gutenberg, and Rieder (arXiv:2510.09124v1, FOCS 2025) obtain tight $O(\log n)$ expected-stretch probabilistic tree embeddings and $O(\log n)$-competitive $\ell_1$-oblivious routings in sequential, parallel, and distributed models with optimal work, depth, and round complexity up to polylogarithmic factors via randomized scale-averaged random-shift decompositions. Two fundamental algorithmic barriers remain unresolved beyond this static randomized breakthrough: (1) determine whether a deterministic algorithm can compute an $O(\log n)$-competitive $\ell_1$-oblivious routing (implicitly supporting polylogarithmic-time routing-table queries) in near-linear $\tilde{O}(m)$ sequential work (or $\tilde{O}(m)$ work and $\mathrm{polylog}(n)$ depth in parallel), and (2) in the fully dynamic setting under an adaptive adversary inserting and deleting weighted edges, determine whether an $O(\log n)$-competitive $\ell_1$-oblivious routing can be maintained with $n^{o(1)}$ (or $\mathrm{polylog}(n)$) amortized update time and recourse per edge update, or establish a super-polylogarithmic trade-off lower bound between competitive ratio and dynamic update time.

## Known

Oblivious $\ell_1$-routing provides congestion- and distance-aware traffic engineering, transshipment preconditioning, and distributed network flow primitives without knowing future demand matrices. While Kyng, Probst Gutenberg, and Rieder (arXiv:2510.09124v1, FOCS 2025) tightly settle static randomized $\ell_1$-oblivious routing in sequential, parallel, and distributed models, both deterministic near-linear-work construction and adaptive-adversary fully dynamic maintenance at the tight $O(\log n)$ competitive ratio remain open.

## Sources

- [Random-Shift Revisited: Tight Approximations for Tree Embeddings and L1-Oblivious Routings (arXiv:2510.09124)](https://arxiv.org/abs/2510.09124)
